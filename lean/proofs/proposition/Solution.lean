-- trureturing-ref: 5b8e56cafe83f464f64a4aaf98e7c3d6320a7129

import Target
import D5.S3.Geometry.Polygons.Roldan.Main

private def cellEquiv :
    Roldan63.Cell ≃ D5.S3.Geometry.Polygons.Roldan.Lattice.Cell where
  toFun c := ⟨c.x, c.y, c.upper⟩
  invFun c := ⟨c.x, c.y, c.upper⟩
  left_inv c := by
    cases c
    rfl
  right_inv c := by
    cases c
    rfl

private abbrev mapCells (s : Finset Roldan63.Cell) :
    Finset D5.S3.Geometry.Polygons.Roldan.Lattice.Cell :=
  s.map cellEquiv.toEmbedding

private theorem mem_equiv_map {α β : Type*} (e : α ≃ β) (s : Finset α) (c : α) :
    e c ∈ s.map e.toEmbedding ↔ c ∈ s := by
  constructor
  · intro h
    obtain ⟨d, hd, hdc⟩ := Finset.mem_map.mp h
    have he : d = c := e.injective hdc
    exact he ▸ hd
  · intro h
    exact Finset.mem_map.mpr ⟨c, h, rfl⟩

private theorem mem_mapCells (s : Finset Roldan63.Cell) (c : Roldan63.Cell) :
    cellEquiv c ∈ mapCells s ↔ c ∈ s :=
  mem_equiv_map cellEquiv s c

private theorem mapCells_surjective : Function.Surjective mapCells := by
  intro s
  refine ⟨s.map cellEquiv.symm.toEmbedding, Finset.ext ?_⟩
  intro d
  obtain ⟨c, rfl⟩ := cellEquiv.surjective d
  rw [mem_mapCells]
  simpa only [Equiv.symm_apply_apply] using (mem_equiv_map cellEquiv.symm s (cellEquiv c))

private theorem cell_region (c : Roldan63.Cell) : (cellEquiv c).region = c.triangle := by
  apply Set.ext
  intro p
  rcases c with ⟨x, y, u⟩
  change p ∈ (⟨x, y, u⟩ : D5.S3.Geometry.Polygons.Roldan.Lattice.Cell).region ↔
    p ∈ (⟨x, y, u⟩ : Roldan63.Cell).triangle
  cases u <;>
    simp only [D5.S3.Geometry.Polygons.Roldan.Lattice.Cell.region, D5.S3.Geometry.Polygons.Roldan.Lattice.Cell.bounds,
      D5.S3.Geometry.Polygons.Roldan.Lattice.Cell.bit,
      D5.S3.Geometry.Polygons.Roldan.Lattice.Bounds.region, D5.S3.Geometry.Polygons.Roldan.Lattice.between,
      Roldan63.Cell.triangle, Set.mem_ofPred_eq,
      Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_zero, Int.cast_one, add_zero]
  · constructor
    · rintro ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, _, hs⟩
      exact ⟨hx₁, hx₂, hy₁, hy₂, hs⟩
    · rintro ⟨hx₁, hx₂, hy₁, hy₂, hs⟩
      exact ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, by linarith, hs⟩
  · constructor
    · rintro ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, hs, _⟩
      exact ⟨hx₁, hx₂, hy₁, hy₂, hs⟩
    · rintro ⟨hx₁, hx₂, hy₁, hy₂, hs⟩
      exact ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, hs, by linarith⟩

private theorem realization_mapCells (s : Finset Roldan63.Cell) :
    D5.S3.Geometry.Polygons.Roldan.Lattice.realization (mapCells s) = Roldan63.region s := by
  apply Set.ext
  intro p
  simp only [D5.S3.Geometry.Polygons.Roldan.Lattice.realization, Set.mem_iUnion, exists_prop,
    Roldan63.region, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, hp⟩
    obtain ⟨d, rfl⟩ := cellEquiv.surjective c
    exact ⟨d, (mem_mapCells s d).mp hc, by simpa only [cell_region] using hp⟩
  · rintro ⟨c, hc, hp⟩
    exact ⟨cellEquiv c, (mem_mapCells s c).mpr hc, by simpa only [cell_region] using hp⟩

private theorem mem_hex_cells (n : ℤ) (c : Roldan63.Cell) :
    cellEquiv c ∈ (D5.S3.Geometry.Polygons.Roldan.Lattice.hex n).cells ↔ c.inHex n := by
  exact (D5.S3.Geometry.Polygons.Roldan.Lattice.Bounds.mem_cells
    (D5.S3.Geometry.Polygons.Roldan.Lattice.hex n) (cellEquiv c)).trans Iff.rfl

private theorem disjoint_mapCells (a b : Finset Roldan63.Cell) :
    Disjoint (mapCells a) (mapCells b) ↔ Disjoint a b := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h c ha hb
    exact h ((mem_mapCells a c).mpr ha) ((mem_mapCells b c).mpr hb)
  · intro h d ha hb
    obtain ⟨c, rfl⟩ := cellEquiv.surjective d
    exact h ((mem_mapCells a c).mp ha) ((mem_mapCells b c).mp hb)

private theorem nonempty_mapCells (s : Finset Roldan63.Cell) : (mapCells s).Nonempty ↔ s.Nonempty := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨c, rfl⟩ := cellEquiv.surjective d
    exact ⟨c, (mem_mapCells s c).mp hd⟩
  · rintro ⟨c, hc⟩
    exact ⟨cellEquiv c, (mem_mapCells s c).mpr hc⟩

private def mapPieces (p : Roldan63.Pieces) : D5.S3.Geometry.Polygons.Roldan.Lattice.Pieces :=
  ⟨mapCells p.first, mapCells p.second, mapCells p.third⟩

private theorem mapPieces_surjective : Function.Surjective mapPieces := by
  rintro ⟨a, b, c⟩
  obtain ⟨a', rfl⟩ := mapCells_surjective a
  obtain ⟨b', rfl⟩ := mapCells_surjective b
  obtain ⟨c', rfl⟩ := mapCells_surjective c
  exact ⟨⟨a', b', c'⟩, rfl⟩

private theorem partitions_mapPieces (n : ℤ) (p : Roldan63.Pieces) :
    (mapPieces p).Partitions n ↔ p.Partitions n := by
  have cover :
      mapCells p.first ∪ mapCells p.second ∪ mapCells p.third =
          (D5.S3.Geometry.Polygons.Roldan.Lattice.hex n).cells ↔
        ∀ c : Roldan63.Cell, c ∈ (p.first ∪ p.second) ∪ p.third ↔ c.inHex n := by
    constructor
    · intro h c
      have hm :
          cellEquiv c ∈ mapCells p.first ∪ mapCells p.second ∪ mapCells p.third ↔
            cellEquiv c ∈ (D5.S3.Geometry.Polygons.Roldan.Lattice.hex n).cells := by rw [h]
      simpa only [Finset.mem_union, mem_mapCells, mem_hex_cells] using hm
    · intro h
      apply Finset.ext
      intro d
      obtain ⟨c, rfl⟩ := cellEquiv.surjective d
      simpa only [Finset.mem_union, mem_mapCells, mem_hex_cells] using h c
  simp only [D5.S3.Geometry.Polygons.Roldan.Lattice.Pieces.Partitions, Roldan63.Pieces.Partitions,
    mapPieces, cover, disjoint_mapCells, nonempty_mapCells, realization_mapCells]

private theorem normSq_eq_sqDist (p q : Roldan63.Plane) :
    D5.S3.Geometry.Polygons.Roldan.Lattice.normSq (p - q) = Roldan63.sqDist p q := rfl

private theorem congruent_mapCells (a b : Finset Roldan63.Cell) :
    D5.S3.Geometry.Polygons.Roldan.Lattice.Congruent
        (D5.S3.Geometry.Polygons.Roldan.Lattice.realization (mapCells a))
        (D5.S3.Geometry.Polygons.Roldan.Lattice.realization (mapCells b)) ↔
      Roldan63.Congruent a b := by
  simp only [D5.S3.Geometry.Polygons.Roldan.Lattice.Congruent, Roldan63.Congruent,
    realization_mapCells, normSq_eq_sqDist]
  constructor
  · rintro ⟨f, himage, hdist⟩
    exact ⟨f, hdist, himage⟩
  · rintro ⟨f, hdist, himage⟩
    exact ⟨f, himage, hdist⟩

private theorem noncongruent_mapPieces (p : Roldan63.Pieces) :
    (mapPieces p).Noncongruent ↔ p.Noncongruent := by
  simp only [D5.S3.Geometry.Polygons.Roldan.Lattice.Pieces.Noncongruent, Roldan63.Pieces.Noncongruent,
    mapPieces, congruent_mapCells]

private theorem defect_mapPieces (p : Roldan63.Pieces) :
    D5.S3.Geometry.Polygons.Roldan.Defect.spread (mapPieces p).first.card (mapPieces p).second.card
      (mapPieces p).third.card = p.defect := by
  simp only [mapPieces, mapCells, Finset.card_map, Roldan63.Pieces.defect,
    D5.S3.Geometry.Polygons.Roldan.Defect.spread, Roldan63.spread]

private theorem spread_add (a b c t : ℤ) :
    Roldan63.spread (a + t) (b + t) (c + t) = Roldan63.spread a b c := by
  unfold Roldan63.spread
  omega

private theorem fullDefect_eq (n x y : ℤ) :
    D5.S3.Geometry.Polygons.Roldan.Defect.fullDefect n x y = Roldan63.fullDefectTwice n x y := by
  let a := D5.S3.Geometry.Polygons.Roldan.Defect.deviation n x
  let b := D5.S3.Geometry.Polygons.Roldan.Defect.deviation n y
  let t := 2 * n ^ 2
  have h₁ : x ^ 2 - n ^ 2 = a + t := by
    dsimp [a, t, D5.S3.Geometry.Polygons.Roldan.Defect.deviation]
    ring
  have h₂ : y ^ 2 - n ^ 2 = b + t := by
    dsimp [b, t, D5.S3.Geometry.Polygons.Roldan.Defect.deviation]
    ring
  have h₃ : 8 * n ^ 2 - x ^ 2 - y ^ 2 = (-a - b) + t := by
    dsimp [a, b, t, D5.S3.Geometry.Polygons.Roldan.Defect.deviation]
    ring
  change 2 * Roldan63.spread a b (-a - b) = Roldan63.fullDefectTwice n x y
  rw [Roldan63.fullDefectTwice, h₁, h₂, h₃, spread_add]

private theorem tDefect_eq (n x : ℤ) :
    D5.S3.Geometry.Polygons.Roldan.Defect.tDefect n x = Roldan63.tDefectTwice n x := rfl

private theorem candidate_eq_minimum (n k : ℤ) :
    D5.S3.Geometry.Polygons.Roldan.Defect.candidate n k / 2 = Roldan63.minimumDefect n k := by
  have h : n < 4 ↔ n ≤ 3 := by omega
  simp only [D5.S3.Geometry.Polygons.Roldan.Defect.candidate, Roldan63.minimumDefect,
    h, tDefect_eq, fullDefect_eq]

private theorem attainable_eq (n : ℤ) :
    {d : ℤ | ∃ q : D5.S3.Geometry.Polygons.Roldan.Lattice.Pieces, q.Partitions n ∧ q.Noncongruent ∧
      D5.S3.Geometry.Polygons.Roldan.Defect.spread q.first.card q.second.card q.third.card = d} =
    {d : ℤ | ∃ p : Roldan63.Pieces, p.Partitions n ∧ p.Noncongruent ∧ p.defect = d} := by
  apply Set.ext
  intro d
  constructor
  · rintro ⟨q, hpart, hnc, hd⟩
    obtain ⟨p, rfl⟩ := mapPieces_surjective q
    exact ⟨p, (partitions_mapPieces n p).mp hpart, (noncongruent_mapPieces p).mp hnc,
      (defect_mapPieces p).symm.trans hd⟩
  · rintro ⟨p, hpart, hnc, hd⟩
    exact ⟨mapPieces p, (partitions_mapPieces n p).mpr hpart, (noncongruent_mapPieces p).mpr hnc,
      (defect_mapPieces p).trans hd⟩

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  dsimp only
  have h := D5.S3.Geometry.Polygons.Roldan.roldan_three_piece_defect_minimum n hn
  dsimp only at h
  simpa only [attainable_eq, candidate_eq_minimum] using h
