import Mathlib

/-! Érika Roldán, *The Sophie Taeuber-Arp Problem*, arXiv:2612.12915v1,
Conjecture 6.3 and Lemma 6.4. -/

/-- A unit triangular cell in axial coordinates. The two orientations divide the
unit coordinate parallelogram at `(x, y)` along the diagonal on which `x + y` has a fixed value. -/
structure Roldan63.Cell where
  x : ℤ
  y : ℤ
  upper : Bool
  deriving DecidableEq

/-- Real axial coordinates in the basis of two unit vectors at 60 degrees. -/
abbrev Roldan63.Plane := ℝ × ℝ

open Roldan63

/-- The closed triangle on either side of `x + y + 1` in the unit parallelogram. -/
def Roldan63.Cell.triangle (c : Cell) : Set Plane :=
  {p | (c.x : ℝ) ≤ p.1 ∧ p.1 ≤ (c.x : ℝ) + 1 ∧
    (c.y : ℝ) ≤ p.2 ∧ p.2 ≤ (c.y : ℝ) + 1 ∧
    (if c.upper then (c.x : ℝ) + (c.y : ℝ) + 1 ≤ p.1 + p.2
     else p.1 + p.2 ≤ (c.x : ℝ) + (c.y : ℝ) + 1)}

/-- The cell is contained in the hexagon given by `|x|, |y|, |x+y| ≤ n`.
The minimum and maximum of the coordinate sum differ by one on each cell. -/
def Roldan63.Cell.inHex (n : ℤ) (c : Cell) : Prop :=
  let s := c.x + c.y + (if c.upper then 1 else 0);
  -n ≤ c.x ∧ c.x + 1 ≤ n ∧ -n ≤ c.y ∧ c.y + 1 ≤ n ∧ -n ≤ s ∧ s + 1 ≤ n

/-- The union of the closed triangular cells of a piece. -/
def Roldan63.region (cells : Finset Cell) : Set Plane :=
  {p | ∃ c ∈ cells, p ∈ c.triangle}

/-- Squared Euclidean distance expressed in the axial basis. -/
def Roldan63.sqDist (p q : Plane) : ℝ :=
  let dx := p.1 - q.1
  let dy := p.2 - q.2
  dx ^ 2 + dx * dy + dy ^ 2

/-- An arbitrary Euclidean plane isometry, including a reflection, can identify pieces. -/
def Roldan63.Congruent (a b : Finset Cell) : Prop :=
  ∃ f : Plane ≃ Plane, (∀ p q, sqDist (f p) (f q) = sqDist p q) ∧
    f '' region a = region b

structure Roldan63.Pieces where
  first : Finset Cell
  second : Finset Cell
  third : Finset Cell

/-- The three nonempty, convex cell unions cover the hexagon and share no cells. -/
def Roldan63.Pieces.Partitions (n : ℤ) (p : Pieces) : Prop :=
  (∀ c : Cell, c ∈ (p.first ∪ p.second) ∪ p.third ↔ c.inHex n) ∧
    Disjoint p.first p.second ∧ Disjoint p.first p.third ∧ Disjoint p.second p.third ∧
    p.first.Nonempty ∧ p.second.Nonempty ∧ p.third.Nonempty ∧
    Convex ℝ (region p.first) ∧ Convex ℝ (region p.second) ∧ Convex ℝ (region p.third)

def Roldan63.Pieces.Noncongruent (p : Pieces) : Prop :=
  ¬ Congruent p.first p.second ∧ ¬ Congruent p.first p.third ∧ ¬ Congruent p.second p.third

def Roldan63.spread (a b c : ℤ) : ℤ := max a (max b c) - min a (min b c)

/-- The defect in elementary triangular cells. -/
def Roldan63.Pieces.defect (p : Pieces) : ℤ :=
  spread p.first.card p.second.card p.third.card

/-- Twice the full-chord defect `I(x, y)` from the three areas in §6. -/
def Roldan63.fullDefectTwice (n x y : ℤ) : ℤ :=
  2 * spread (x ^ 2 - n ^ 2) (y ^ 2 - n ^ 2) (8 * n ^ 2 - x ^ 2 - y ^ 2)

/-- Twice `II(x)` from Lemma 6.4. The residue gives the distance to a multiple of four. -/
def Roldan63.tDefectTwice (n x : ℤ) : ℤ :=
  let e := x ^ 2 - 3 * n ^ 2
  let r := (x - n) % 4
  let l := (3 * n - x) * min r (4 - r)
  max (2 * l) (3 * |e| + l)

/-- The conjectural value in source units, with the two terms using `k + 1`
omitted at side lengths two and three. -/
def Roldan63.minimumDefect (n k : ℤ) : ℤ :=
  (if n ≤ 3 then tDefectTwice n k
   else min (tDefectTwice n k) (min (tDefectTwice n (k + 1)) (fullDefectTwice n k (k + 1)))) / 2

/-- For every admissible side length, the displayed value is attained and is a lower bound
for every admissible defect. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    let k : ℤ := (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ)
    IsLeast
      {d : ℤ | ∃ p : Roldan63.Pieces, p.Partitions n ∧ p.Noncongruent ∧ p.defect = d}
      (Roldan63.minimumDefect n k)
