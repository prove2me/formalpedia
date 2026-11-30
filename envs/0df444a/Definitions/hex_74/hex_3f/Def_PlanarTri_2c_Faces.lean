-- Prove2me | Definitions.hex_74.hex_3f.Def_PlanarTri_2c_Faces
-- name    : PlanarTri_2c_Faces
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:15:07.226318+00:00
-- url     : https://prove2.me/theorems/743f0e0d-b198-52d0-84d7-b88ee0f69125
-- title:
--   Faces of polygonal plane drawings: corners, face arcs, crossings and connectivity
-- statement:
--   Library module (part 2 of 3; supersedes `PlanarTri_2_Faces` and `PlanarTri_2b_Faces`, whose import closures were too large for the platform's import parser; builds on `PlanarTri_1c_Rotations`) supporting the theorem that a maximal planar drawing carries a triangular map.
--
--   For a polygonal drawing `WSPlanar.PDraw H` it proves:
--
--   1. **Face walks stay in one face.** The corner following a dart $d$ and the corner following $\varphi(d)$ lie in the same component of $\mathbb C\setminus K$ (thin strips along the left side of the edge chain, linked through bend sectors).
--   2. **Seen points.** A point $z\notin K$ that sees a point $p\in K$ along a segment lies in the same face as a point seeing an end vertex of an edge through $p$.
--   3. **Face arcs.** Two points of a closed set $K$ seen from the same face are joined by a polygonal arc meeting $K$ only at its ends.
--   4. **No crossing diagonals.** On a face walk $w_0w_1w_2w_3$ of four distinct vertices, the edges $w_0w_2$ and $w_1w_3$ cannot both be present (Jordan curve theorem for the polygon formed by a face arc and the edge $w_1w_3$).
--   5. **Connectivity.** If no non-edge can be added along an arc meeting the drawing only at its ends, the graph is connected (closest points of two components).
--
--   **Formalization Note.** Sorry-free; uses the Schoenflies_* platform definitions (polygonal Jordan curve theorem, simple polygonal arcs). Namespace `WSPlanar`.
--
--   It also contains the set-level translation of `WilliamsonShmoys.HasPlanarDrawingOn` drawings to the Schoenflies `Plane`, and copies of three small Schoenflies lemmas (`IsArcBetween.eq_of_subset`, `isSeparating_of_isJordanCurve`, `poly_append_of_eq`, renamed with suffix `X`).
-- source:
--   Standard argument that a maximal plane graph is a triangulation; see R. Diestel, Graph Theory (5th ed., Springer 2017), Section 4.2 (Proposition 4.2.8: every maximal plane graph with at least three vertices is a triangulation); polygonal Jordan curve and plane-graph facts from the Schoenflies_* platform library.

import Definitions.hex_db.hex_68.Def_PlanarTri_1c_Rotations
import Definitions.hex_b3.hex_c5.Def_Schoenflies_Realization
import Definitions.hex_c6.hex_b4.Def_Schoenflies_Graph_Redrawing
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

-- ===== from Solutions/PL/SchoenX.lean =====
section
/-! # Two lemmas copied from the Schoenflies platform library

Copied (with renaming, to avoid clashes) from `Schoenflies_FaceCyclesProof`
(`Schoenflies.IsArcBetween.eq_of_subset`) and `Schoenflies_FaceCyclesLand`
(`Schoenflies.isSeparating_of_isJordanCurve`), Copyright (c) 2026 Álvaro Begué, Apache 2.0.
Importing those modules directly makes the platform's import graph too wide. -/

set_option autoImplicit false

open Metric Set unitInterval

namespace Schoenflies

/-- An arc between two points contained in an arc between the same two points is all of it. -/
theorem IsArcBetween.eqOfSubsetX {A B : Set Plane} {p q : Plane}
    (hA : IsArcBetween A p q) (hB : IsArcBetween B p q) (hBA : B ⊆ A) : B = A := by
  obtain ⟨f, hc, hi, hAim, hf0, hf1⟩ := hA
  refine Set.Subset.antisymm hBA fun x hx => ?_
  by_contra hxB
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ I, f t = x := by rw [← hAim] at hx; exact hx
  -- The parameter is strictly inside, since both ends belong to `B`.
  have ht0 : (0 : ℝ) < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · exact absurd (hf0 ▸ hB.left_mem) hxB
    · exact h
  have ht1 : t < 1 := by
    rcases eq_or_lt_of_le ht.2 with rfl | h
    · exact absurd (hf1 ▸ hB.right_mem) hxB
    · exact h
  obtain ⟨V₁, hV₁open, hV₁⟩ := image_isRelOpen hc hi (U := Iio t) isOpen_Iio
  obtain ⟨V₂, hV₂open, hV₂⟩ := image_isRelOpen hc hi (U := Ioi t) isOpen_Ioi
  rw [hAim] at hV₁ hV₂
  -- The two halves are disjoint, by injectivity of the parametrisation.
  have hdisj : (A ∩ (V₁ ∩ V₂)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z ⟨hzA, hz₁, hz₂⟩ => ?_
    obtain ⟨s, hs, rfl⟩ : z ∈ f '' (Iio t ∩ I) := by rw [hV₁]; exact ⟨hz₁, hzA⟩
    obtain ⟨r, hr, hrs⟩ : f s ∈ f '' (Ioi t ∩ I) := by rw [hV₂]; exact ⟨hz₂, hzA⟩
    have hrs' : r = s := hi hr.2 hs.2 hrs
    have h1 : t < r := hr.1
    have h2 : s < t := hs.1
    rw [hrs'] at h1
    linarith
  -- `B` misses the removed point, so it lies in the union of the two halves.
  have hsub : B ⊆ V₁ ∪ V₂ := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ I, f s = z := by
      have := hBA hz; rw [← hAim] at this; exact this
    have hst : s ≠ t := by rintro rfl; exact hxB hz
    rcases lt_or_gt_of_ne hst with h | h
    · exact Or.inl (by
        have : f s ∈ V₁ ∩ A := by rw [← hV₁]; exact ⟨s, ⟨h, hs⟩, rfl⟩
        exact this.1)
    · exact Or.inr (by
        have : f s ∈ V₂ ∩ A := by rw [← hV₂]; exact ⟨s, ⟨h, hs⟩, rfl⟩
        exact this.1)
  have hp₁ : (B ∩ V₁).Nonempty := by
    refine ⟨p, hB.left_mem, ?_⟩
    have : f 0 ∈ V₁ ∩ A := by rw [← hV₁]; exact ⟨0, ⟨ht0, zero_mem_I⟩, rfl⟩
    exact hf0 ▸ this.1
  have hq₂ : (B ∩ V₂).Nonempty := by
    refine ⟨q, hB.right_mem, ?_⟩
    have : f 1 ∈ V₂ ∩ A := by rw [← hV₂]; exact ⟨1, ⟨ht1, one_mem_I⟩, rfl⟩
    exact hf1 ▸ this.1
  obtain ⟨z, hzB, hz⟩ :=
    hB.isArc.isConnected.isPreconnected V₁ V₂ hV₁open hV₂open hsub hp₁ hq₂
  rw [Set.eq_empty_iff_forall_notMem] at hdisj
  exact hdisj z ⟨hBA hzB, hz⟩


/-- A polygonal Jordan curve separates the plane. -/
theorem isSeparating_of_isJordanCurveX {S : Set Plane} (hJ : IsJordanCurve S)
    (hP : IsPolygonal S) : IsSeparating S := by
  obtain ⟨m, Q, hQ⟩ := exists_closedPolygon hJ hP
  exact hQ ▸ Q.isSeparating_carrier

/-- **Appending two vertex lists joins their carriers by one segment.** The segment runs from
the last vertex of the first list to the first vertex of the second, and is degenerate — hence
contributes nothing — exactly when the two lists already share that vertex. -/
theorem poly_append_joinX : ∀ {as : List Plane} (h₁ : as ≠ []) {bs : List Plane} (h₂ : bs ≠ []),
    poly (as ++ bs) = poly as ∪ segment ℝ (as.getLast h₁) (bs.head h₂) ∪ poly bs
  | [], h₁, _, _ => absurd rfl h₁
  | [x], _, bs, h₂ => by
    rw [List.singleton_append, poly_cons_of_ne_nil h₂, poly_singleton,
      List.getLast_singleton]
    rw [Set.union_assoc, Set.singleton_union]
    exact (Set.insert_eq_self.2
      (Set.mem_union_left _ (left_mem_segment ℝ x (bs.head h₂)))).symm
  | x :: y :: as, _, bs, h₂ => by
    have hne : (y :: as) ≠ [] := List.cons_ne_nil _ _
    rw [List.cons_append, poly_cons_of_ne_nil (by simp), poly_cons_cons,
      poly_append_joinX hne h₂, List.head_append_of_ne_nil hne,
      List.getLast_cons hne]
    ac_rfl

/-- **Two polylines meeting end to head concatenate.** The joining segment collapses to the
shared vertex. -/
theorem poly_append_of_eqX {as bs : List Plane} (h₁ : as ≠ []) (h₂ : bs ≠ [])
    (h : as.getLast h₁ = bs.head h₂) : poly (as ++ bs) = poly as ∪ poly bs := by
  rw [poly_append_joinX h₁ h₂, h, segment_same, Set.union_assoc, Set.singleton_union,
    Set.insert_eq_self.2 (head_mem_poly h₂)]

end Schoenflies
end

-- ===== from Solutions/PL/Face.lean =====
section
/-! # Faces: corners along a face fc_walk lie in one face; points seeing the drawing -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Complex Set Real Classical

namespace WSPlanar

theorem fc_isCompact_segC (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (AffineMap.lineMap_continuous)

theorem fc_cpoly_seg : ∀ {l : List ℂ} {z : ℂ}, z ∈ cpoly l → 2 ≤ l.length →
    ∃ j, j + 1 < l.length ∧ z ∈ segment ℝ (l.getD j 0) (l.getD (j + 1) 0)
  | [], _, h, _ => by simp [cpoly] at h
  | [_], _, _, hl => by simp at hl
  | u :: v :: rest, z, h, _ => by
    rcases h with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    · rcases rest with _ | ⟨w, rest⟩
      · simp only [cpoly, mem_singleton_iff] at h
        subst h
        exact ⟨0, by simp, by simpa using right_mem_segment ℝ u z⟩
      · obtain ⟨j, hj, hz⟩ := fc_cpoly_seg h (by simp)
        exact ⟨j + 1, by simp at hj ⊢; omega, by simpa using hz⟩

namespace PDraw

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} (D : PDraw H)

/-! ### Points of a chain -/

/-- The `i`-th point of the chain from `x` to `y`. -/
def fc_pt (x y : V) (i : ℕ) : ℂ := (D.path x y).getD i 0

theorem fc_pt_eq {x y : V} {i : ℕ} (hi : i < (D.path x y).length) :
    D.fc_pt x y i = (D.path x y)[i] := by
  unfold fc_pt; rw [List.getD_eq_getElem]

theorem fc_pt_mem {x y : V} {i : ℕ} (hi : i < (D.path x y).length) : D.fc_pt x y i ∈ D.path x y := by
  rw [D.fc_pt_eq hi]; exact List.getElem_mem _

theorem fc_pt_consec {x y : V} {i : ℕ} (hi : i + 1 < (D.path x y).length) :
    ConsecPair (D.path x y) (D.fc_pt x y i) (D.fc_pt x y (i + 1)) :=
  ⟨i, hi, (D.fc_pt_eq _).symm, (D.fc_pt_eq _).symm⟩

theorem fc_pt_inj {x y : V} (h : H.Adj x y) {i j : ℕ} (hi : i < (D.path x y).length)
    (hj : j < (D.path x y).length) (he : D.fc_pt x y i = D.fc_pt x y j) : i = j := by
  rw [D.fc_pt_eq hi, D.fc_pt_eq hj] at he
  exact (List.Nodup.getElem_inj_iff (D.path_nodup x y h)).1 he

theorem fc_pt_zero {x y : V} (h : H.Adj x y) : D.fc_pt x y 0 = D.pos x := by
  rw [D.fc_pt_eq (by have := D.path_len x y h; omega)]; exact D.path_get0 h _

theorem fc_pt_last {x y : V} (h : H.Adj x y) : D.fc_pt x y ((D.path x y).length - 1) = D.pos y := by
  have hl := D.path_len x y h
  have := D.path_last x y h
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
  rw [D.fc_pt_eq (by omega)]; simpa using this

theorem fc_len_rev (x y : V) : (D.path y x).length = (D.path x y).length := by
  rw [D.path_rev x y]; simp

theorem fc_pt_rev {x y : V} {i : ℕ} (hi : i < (D.path x y).length) :
    D.fc_pt y x i = D.fc_pt x y ((D.path x y).length - 1 - i) := by
  unfold fc_pt
  rw [D.path_rev x y, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse,
    List.getD_eq_getElem]

theorem fc_dir_eq {x y : V} (h : H.Adj x y) : D.dir x y = D.fc_pt x y 1 - D.fc_pt x y 0 := by
  rw [D.fc_pt_zero h]; rfl

theorem fc_dir_rev_eq {x y : V} (h : H.Adj x y) :
    D.dir y x = D.fc_pt x y ((D.path x y).length - 2) - D.fc_pt x y ((D.path x y).length - 1) := by
  have hl := D.path_len x y h
  rw [D.fc_dir_eq h.symm, D.fc_pt_rev (show 1 < (D.path x y).length by omega),
    D.fc_pt_rev (show 0 < (D.path x y).length by omega)]
  congr 2

theorem fc_pt_mem_cpoly {x y : V} {i : ℕ} (hi : i < (D.path x y).length) :
    D.fc_pt x y i ∈ cpoly (D.path x y) := mem_cpoly_of_mem (D.fc_pt_mem hi)

theorem fc_seg_sub_cpoly {x y : V} {i : ℕ} (hi : i + 1 < (D.path x y).length) :
    segment ℝ (D.fc_pt x y i) (D.fc_pt x y (i + 1)) ⊆ cpoly (D.path x y) :=
  consec_mem_cpoly (D.fc_pt_consec hi)

theorem fc_mem_cpoly_iff_seg {x y : V} (h : H.Adj x y) {z : ℂ} :
    z ∈ cpoly (D.path x y) ↔ ∃ j, j + 1 < (D.path x y).length ∧
      z ∈ segment ℝ (D.fc_pt x y j) (D.fc_pt x y (j + 1)) := by
  constructor
  · intro hz; exact fc_cpoly_seg hz (D.path_len x y h)
  · rintro ⟨j, hj, hz⟩; exact D.fc_seg_sub_cpoly hj hz

theorem fc_cpoly_rev_sub {x y : V} (h : H.Adj x y) {z : ℂ} (hz : z ∈ cpoly (D.path y x)) :
    z ∈ cpoly (D.path x y) := by
  obtain ⟨j, hj, hz⟩ := (D.fc_mem_cpoly_iff_seg h.symm).1 hz
  rw [D.fc_len_rev] at hj
  rw [D.fc_pt_rev (x := x) (y := y) (i := j) (by omega),
    D.fc_pt_rev (x := x) (y := y) (i := j + 1) (by omega)] at hz
  have hj' : (D.path x y).length - 1 - (j + 1) + 1 < (D.path x y).length := by omega
  apply D.fc_seg_sub_cpoly hj'
  have e : (D.path x y).length - 1 - (j + 1) + 1 = (D.path x y).length - 1 - j := by omega
  rw [e, segment_symm]; exact hz

theorem fc_cpoly_rev {x y : V} (h : H.Adj x y) {z : ℂ} :
    z ∈ cpoly (D.path y x) ↔ z ∈ cpoly (D.path x y) :=
  ⟨D.fc_cpoly_rev_sub h, D.fc_cpoly_rev_sub h.symm⟩

/-! ### Pieces of the drawing -/

abbrev fc_Idx (D : PDraw H) := Σ p : V × V, Fin (D.path p.1 p.2).length

/-- A fc_piece: one segment of one chain. -/
def fc_piece (s : D.fc_Idx) : Set ℂ :=
  {z | H.Adj s.1.1 s.1.2 ∧ s.2.1 + 1 < (D.path s.1.1 s.1.2).length ∧
    z ∈ segment ℝ (D.fc_pt s.1.1 s.1.2 s.2.1) (D.fc_pt s.1.1 s.1.2 (s.2.1 + 1))}

theorem fc_isClosed_piece (s : D.fc_Idx) : IsClosed (D.fc_piece s) := by
  by_cases hc : H.Adj s.1.1 s.1.2 ∧ s.2.1 + 1 < (D.path s.1.1 s.1.2).length
  · have : D.fc_piece s = segment ℝ (D.fc_pt s.1.1 s.1.2 s.2.1) (D.fc_pt s.1.1 s.1.2 (s.2.1 + 1)) := by
      ext z; simp [fc_piece, hc]
    rw [this]; exact (fc_isCompact_segC _ _).isClosed
  · have : D.fc_piece s = ∅ := by
      ext z; simp only [fc_piece, mem_setOf_eq, mem_empty_iff_false, iff_false]; tauto
    rw [this]; exact isClosed_empty

theorem fc_K_pieces {z : ℂ} (hz : z ∈ D.K) : (∃ s, z ∈ D.fc_piece s) ∨ z ∈ range D.pos := by
  rcases hz with hz | hz
  · left
    obtain ⟨x, y, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨h, hz⟩ := mem_iUnion.1 hz
    obtain ⟨j, hj, hz⟩ := (D.fc_mem_cpoly_iff_seg h).1 hz
    exact ⟨⟨(x, y), ⟨j, show j < (D.path x y).length by omega⟩⟩, h, hj, hz⟩
  · right; exact hz

/-- The part of the drawing made of pieces (and vertices) missing `S`. -/
def fc_Kfar (S : Set ℂ) : Set ℂ :=
  (⋃ s : D.fc_Idx, ⋃ (_ : Disjoint (D.fc_piece s) S), D.fc_piece s) ∪
    ⋃ w : V, ⋃ (_ : D.pos w ∉ S), {D.pos w}

theorem fc_isClosed_Kfar (S : Set ℂ) : IsClosed (D.fc_Kfar S) := by
  apply IsClosed.union
  · exact isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun _ => D.fc_isClosed_piece s
  · exact isClosed_iUnion_of_finite fun w => isClosed_iUnion_of_finite fun _ => isClosed_singleton

theorem fc_disjoint_Kfar (S : Set ℂ) : Disjoint (D.fc_Kfar S) S := by
  rw [Set.disjoint_left]
  intro z hz hzS
  rcases hz with hz | hz
  · obtain ⟨s, hz⟩ := mem_iUnion.1 hz
    obtain ⟨hd, hz⟩ := mem_iUnion.1 hz
    exact Set.disjoint_left.1 hd hz hzS
  · obtain ⟨w, hz⟩ := mem_iUnion.1 hz
    obtain ⟨hw, hz⟩ := mem_iUnion.1 hz
    rw [mem_singleton_iff] at hz; subst hz; exact hw hzS

theorem fc_K_cover (S : Set ℂ) {z : ℂ} (hz : z ∈ D.K) :
    z ∈ D.fc_Kfar S ∨ (∃ s, (D.fc_piece s ∩ S).Nonempty ∧ z ∈ D.fc_piece s) ∨ (z ∈ range D.pos ∧ z ∈ S) := by
  rcases D.fc_K_pieces hz with ⟨s, hs⟩ | ⟨w, rfl⟩
  · by_cases hd : Disjoint (D.fc_piece s) S
    · left; left; exact mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨hd, hs⟩⟩
    · right; left; exact ⟨s, Set.not_disjoint_iff_nonempty_inter.1 hd, hs⟩
  · by_cases hw : D.pos w ∈ S
    · right; right; exact ⟨⟨w, rfl⟩, hw⟩
    · left; right; exact mem_iUnion.2 ⟨w, mem_iUnion.2 ⟨hw, rfl⟩⟩

/-! ### Classifying pieces through a point of a chain -/

theorem fc_piece_base {u v x y : V} (huv : H.Adj u v) (hxy : H.Adj x y) {j : ℕ}
    (hj : j + 1 < (D.path x y).length) {z : ℂ}
    (hz : z ∈ segment ℝ (D.fc_pt x y j) (D.fc_pt x y (j + 1))) (hzc : z ∈ cpoly (D.path u v)) :
    (∃ w, z = D.pos w ∧ (w = u ∨ w = v)) ∨ ∃ j', j' + 1 < (D.path u v).length ∧
      s(D.fc_pt x y j, D.fc_pt x y (j + 1)) = s(D.fc_pt u v j', D.fc_pt u v (j' + 1)) := by
  by_cases hs : s(u, v) = s(x, y)
  · right
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨j, hj, rfl⟩
    · rw [D.fc_len_rev] at hj
      refine ⟨(D.path u v).length - 2 - j, by omega, ?_⟩
      rw [D.fc_pt_rev (x := u) (y := v) (i := j) (by omega),
        D.fc_pt_rev (x := u) (y := v) (i := j + 1) (by omega), Sym2.eq_swap]
      congr 2 <;> omega
  · left
    obtain ⟨w, hw, h1, -⟩ := D.arc_inter u v x y huv hxy hs z hzc (D.fc_seg_sub_cpoly hj hz)
    exact ⟨w, hw, h1⟩

theorem fc_segment_eq_of_sym2 {a b c d : ℂ} (h : s(a, b) = s(c, d)) :
    segment ℝ a b = segment ℝ c d := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm ℝ _ _


theorem fc_pt_ne_of_ne {x y : V} (h : H.Adj x y) {i j : ℕ} (hi : i < (D.path x y).length)
    (hj : j < (D.path x y).length) (hij : i ≠ j) : D.fc_pt x y i ≠ D.fc_pt x y j :=
  fun he => hij (D.fc_pt_inj h hi hj he)

/-- A vertex position lying on a chain is one of its two ends. -/
theorem fc_pos_on_chain {u v : V} (huv : H.Adj u v) {w : V} (hw : D.pos w ∈ cpoly (D.path u v)) :
    D.pos w = D.fc_pt u v 0 ∨ D.pos w = D.fc_pt u v ((D.path u v).length - 1) := by
  rcases D.arc_vert u v w huv hw with rfl | rfl
  · left; rw [D.fc_pt_zero huv]
  · right; rw [D.fc_pt_last huv]

theorem fc_node_ne_pos {u v : V} (huv : H.Adj u v) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 1 < (D.path u v).length) (w : V) : D.fc_pt u v i ≠ D.pos w := by
  intro he
  have hw : D.pos w ∈ cpoly (D.path u v) := he ▸ D.fc_pt_mem_cpoly (by omega)
  rcases D.fc_pos_on_chain huv hw with h | h
  · exact D.fc_pt_ne_of_ne huv (by omega) (by omega) (show i ≠ 0 by omega) (he.trans h)
  · exact D.fc_pt_ne_of_ne huv (by omega) (by omega) (show i ≠ (D.path u v).length - 1 by omega)
      (he.trans h)

theorem fc_strip_class {u v : V} (huv : H.Adj u v) {i : ℕ} (hi : i + 1 < (D.path u v).length)
    {z : ℂ} (hz : z ∈ segment ℝ (D.fc_pt u v i) (D.fc_pt u v (i + 1))) (hzA : z ≠ D.fc_pt u v i)
    (hzB : z ≠ D.fc_pt u v (i + 1)) {x y : V} (hxy : H.Adj x y) {j : ℕ}
    (hj : j + 1 < (D.path x y).length) (hz' : z ∈ segment ℝ (D.fc_pt x y j) (D.fc_pt x y (j + 1))) :
    segment ℝ (D.fc_pt x y j) (D.fc_pt x y (j + 1)) = segment ℝ (D.fc_pt u v i) (D.fc_pt u v (i + 1)) := by
  rcases D.fc_piece_base huv hxy hj hz' (D.fc_seg_sub_cpoly hi hz) with ⟨w, rfl, -⟩ | ⟨j', hj', hs⟩
  · exfalso
    have hmem : D.pos w ∈ D.path u v := by
      rcases D.fc_pos_on_chain huv (D.fc_seg_sub_cpoly hi hz) with h | h
      · rw [h]; exact D.fc_pt_mem (by omega)
      · rw [h]; exact D.fc_pt_mem (by omega)
    rcases D.seg_avoid u v huv _ _ (D.fc_pt_consec hi) _ hmem hz with h | h
    · exact hzA h
    · exact hzB h
  · rw [fc_segment_eq_of_sym2 hs]
    by_cases hAB : s(D.fc_pt u v j', D.fc_pt u v (j' + 1)) = s(D.fc_pt u v i, D.fc_pt u v (i + 1))
    · exact fc_segment_eq_of_sym2 hAB
    · exfalso
      rw [fc_segment_eq_of_sym2 hs] at hz'
      rcases D.seg_meet u v huv _ _ _ _ (D.fc_pt_consec hi) (D.fc_pt_consec hj') (Ne.symm hAB) z hz hz'
        with h | h
      · exact hzA h
      · exact hzB h

theorem fc_node_class {u v : V} (huv : H.Adj u v) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 1 < (D.path u v).length) {x y : V} (hxy : H.Adj x y) {j : ℕ}
    (hj : j + 1 < (D.path x y).length)
    (hq : D.fc_pt u v i ∈ segment ℝ (D.fc_pt x y j) (D.fc_pt x y (j + 1))) :
    segment ℝ (D.fc_pt x y j) (D.fc_pt x y (j + 1)) = segment ℝ (D.fc_pt u v i) (D.fc_pt u v (i - 1)) ∨
    segment ℝ (D.fc_pt x y j) (D.fc_pt x y (j + 1)) = segment ℝ (D.fc_pt u v i) (D.fc_pt u v (i + 1)) := by
  rcases D.fc_piece_base huv hxy hj hq (D.fc_pt_mem_cpoly (by omega)) with ⟨w, hw, -⟩ | ⟨j', hj', hs⟩
  · exact absurd hw (D.fc_node_ne_pos huv hi0 hi w)
  · rw [fc_segment_eq_of_sym2 hs] at hq ⊢
    rcases D.seg_avoid u v huv _ _ (D.fc_pt_consec hj') _ (D.fc_pt_mem (by omega)) hq with h | h
    · have := D.fc_pt_inj huv (by omega) (by omega) h
      subst this; right; rfl
    · have := D.fc_pt_inj huv (by omega) (by omega) h
      subst this; left
      rw [segment_symm]; rfl

theorem fc_mem_segment_iff_param {q p' z : ℂ} (hz : z ∈ segment ℝ q p') :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = q + (t : ℂ) * (p' - q) := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
  exact ⟨t, h0, h1, by simp [Complex.real_smul]⟩

/-- Near an interior node of a chain, the drawing is the two adjacent segments. -/
theorem fc_node_local {u v : V} (huv : H.Adj u v) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 1 < (D.path u v).length) :
    ∃ R > 0, LocalAt D.K (D.fc_pt u v i) {D.fc_pt u v (i - 1) - D.fc_pt u v i,
      D.fc_pt u v (i + 1) - D.fc_pt u v i} R := by
  set q := D.fc_pt u v i
  have hq : q ∉ D.fc_Kfar {q} := fun h => Set.disjoint_left.1 (D.fc_disjoint_Kfar {q}) h rfl
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (D.fc_isClosed_Kfar {q}).isOpen_compl q hq
  refine ⟨R, hR, ?_⟩
  intro z hzK hzR
  rcases D.fc_K_cover {q} hzK with h | ⟨s, ⟨y, hy, rfl⟩, hzs⟩ | ⟨⟨w, rfl⟩, hw⟩
  · exact absurd h (hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hzR))
  · obtain ⟨hadj, hj, hqs⟩ := hy
    obtain ⟨-, -, hzs⟩ := hzs
    have key : ∀ p' : ℂ, segment ℝ (D.fc_pt s.1.1 s.1.2 s.2.1) (D.fc_pt s.1.1 s.1.2 (s.2.1 + 1)) =
        segment ℝ q p' → p' - q ∈ ({D.fc_pt u v (i - 1) - q, D.fc_pt u v (i + 1) - q} : Set ℂ) →
        z = q ∨ ∃ c ∈ ({D.fc_pt u v (i - 1) - q, D.fc_pt u v (i + 1) - q} : Set ℂ),
          ∃ s : ℝ, 0 < s ∧ z = q + (s : ℂ) * c := by
      intro p' he hp'
      rw [he] at hzs
      obtain ⟨t, ht0, -, rfl⟩ := fc_mem_segment_iff_param hzs
      rcases ht0.lt_or_eq with ht | ht
      · exact Or.inr ⟨p' - q, hp', t, ht, rfl⟩
      · left; rw [← ht]; simp
    rcases D.fc_node_class huv hi0 hi hadj hj hqs with he | he
    · exact key _ he (Or.inl rfl)
    · exact key _ he (Or.inr rfl)
  · exact absurd hw.symm (D.fc_node_ne_pos huv hi0 hi w)

theorem fc_not_mem_seg_of_im {A a : ℂ} (ha : a ≠ 0) {t s : ℝ} (hs : s ≠ 0) :
    A + ((t : ℂ) + (s : ℂ) * I) * a ∉ segment ℝ A (A + a) := by
  intro h
  obtain ⟨r, -, -, hr⟩ := fc_mem_segment_iff_param h
  have : ((t : ℂ) - r + (s : ℂ) * I) * a = 0 := by linear_combination hr
  rcases mul_eq_zero.1 this with h1 | h1
  · have := congrArg Complex.im h1; simp at this; exact hs this
  · exact ha h1

/-- The thin strip on the left of the middle part of a segment of a chain misses the drawing. -/
theorem fc_strip_disjoint {u v : V} (huv : H.Adj u v) {i : ℕ} (hi : i + 1 < (D.path u v).length)
    {t1 t2 : ℝ} (h1 : 0 < t1) (h12 : t1 < t2) (h2 : t2 < 1) :
    ∃ ε > 0, Disjoint (Strip (D.fc_pt u v i) (D.fc_pt u v (i + 1) - D.fc_pt u v i) t1 t2 ε) D.K := by
  set A := D.fc_pt u v i
  set B := D.fc_pt u v (i + 1)
  set a := B - A
  have hAB : A ≠ B := D.fc_pt_ne_of_ne huv (by omega) hi (by omega)
  have ha : a ≠ 0 := sub_ne_zero.2 hAB.symm
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hBA : A + a = B := by simp [a]
  set M := (fun t : ℝ => A + (t : ℂ) * a) '' Icc t1 t2
  have hMc : IsCompact M := isCompact_Icc.image (by fun_prop)
  have hMseg : ∀ z ∈ M, z ∈ segment ℝ A B ∧ z ≠ A ∧ z ≠ B := by
    rintro z ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [segment_eq_image']
      exact ⟨t, ⟨by linarith, by linarith⟩, by simp [a, Complex.real_smul]⟩
    · intro he
      have : (t : ℂ) * a = 0 := by linear_combination he
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by exact_mod_cast h : t = 0) (by linarith)
      · exact ha h
    · intro he
      have : ((t : ℂ) - 1) * a = 0 := by linear_combination he - hBA
      rcases mul_eq_zero.1 this with h | h
      · have : t = 1 := by
          have := congrArg Complex.re h; simp at this; linarith
        linarith
      · exact ha h
  obtain ⟨δ, hδ, hth⟩ := hMc.exists_thickening_subset_open (D.fc_isClosed_Kfar M).isOpen_compl
    (fun z hz hzK => Set.disjoint_left.1 (D.fc_disjoint_Kfar M) hzK hz)
  refine ⟨δ / ‖a‖, by positivity, ?_⟩
  rw [Set.disjoint_left]
  rintro y ⟨⟨t, s⟩, ⟨⟨ht1, ht2⟩, ⟨hs0, hsε⟩⟩, rfl⟩ hyK
  simp only at hyK hsε
  have hnotseg : A + ((t : ℂ) + (s : ℂ) * I) * a ∉ segment ℝ A B := by
    rw [← hBA]; exact fc_not_mem_seg_of_im ha hs0.ne'
  rcases D.fc_K_cover M hyK with h | ⟨σ, ⟨z, hzσ, hzM⟩, hyσ⟩ | ⟨-, hyM⟩
  · apply hth _ h
    rw [Metric.mem_thickening_iff]
    refine ⟨A + (t : ℂ) * a, ⟨t, ⟨ht1.le, ht2.le⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have : A + ((t : ℂ) + (s : ℂ) * I) * a - (A + (t : ℂ) * a) = (s : ℂ) * I * a := by ring
    rw [this, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hs0.le,
      mul_one]
    rwa [lt_div_iff₀ hna] at hsε
  · obtain ⟨hadj, hj, hzσ⟩ := hzσ
    obtain ⟨-, -, hyσ⟩ := hyσ
    obtain ⟨hzs, hzA, hzB⟩ := hMseg z hzM
    rw [D.fc_strip_class huv hi hzs hzA hzB hadj hj hzσ] at hyσ
    exact hnotseg hyσ
  · exact hnotseg (hMseg _ hyM).1


/-! ### Corners and links along a chain -/

theorem fc_Sec_mono {x a : ℂ} {γ R R' : ℝ} (h : R ≤ R') : Sec x a γ R ⊆ Sec x a γ R' := by
  apply Set.image_mono
  exact prod_mono (Ioo_subset_Ioo_right h) subset_rfl

theorem fc_corner_disjoint (d : H.Dart) :
    ∃ R > 0, Disjoint (Sec (D.pos d.fst) (D.dir d.fst d.snd) (D.gap d) R) D.K := by
  obtain ⟨R, hR, hL, -⟩ := D.local_at d.fst
  refine ⟨R, hR, Sec_disjoint hL (ccw_le _ _) ?_⟩
  rintro c ⟨w, rfl⟩
  exact ⟨D.dir_ne_zero w.2, (D.dirs d.fst).next_min ⟨d.snd, (H.mem_neighborSet _ _).2 d.adj⟩ w⟩

theorem fc_gap_pos (d : H.Dart) : 0 < D.gap d := ccw_pos _ _

theorem fc_gap_le (d : H.Dart) : D.gap d ≤ 2 * π := ccw_le _ _

theorem fc_cornerPt_of_mem (d : H.Dart) {R : ℝ}
    (hR : Disjoint (Sec (D.pos d.fst) (D.dir d.fst d.snd) (D.gap d) R) D.K) {y : ℂ}
    (hy : y ∈ Sec (D.pos d.fst) (D.dir d.fst d.snd) (D.gap d) (R / 2)) : D.CornerPt d y := by
  obtain ⟨⟨r, θ⟩, ⟨⟨hr0, hr⟩, ⟨hθ0, hθ⟩⟩, rfl⟩ := hy
  exact ⟨r, θ, hr0, hθ0, hθ, rfl, hR.mono_left (fc_Sec_mono (by linarith))⟩

theorem fc_gap_phi (d : H.Dart) :
    D.gap (D.phi d) = ccw (D.dir d.snd (D.phi d).snd) (D.dir d.snd d.fst) := by
  unfold gap phi phiOf; simp

theorem fc_sec_sameFace {x a : ℂ} {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R)
    (hd : Disjoint (Sec x a γ R) D.K) {y y' : ℂ} (hy : y ∈ Sec x a γ R) (hy' : y' ∈ Sec x a γ R) :
    SameFace D.K y y' :=
  sameFace_of_connected (isConnected_Sec x a hγ hR).isPreconnected hd hy hy'

/-- A segment of a chain links a sector starting along it to a sector ending along it. -/
theorem fc_seg_link {u v : V} (huv : H.Adj u v) {i : ℕ} (hi : i + 1 < (D.path u v).length)
    {γ R ρ : ℝ} (b : ℂ) (hγ : 0 < γ) (hγ2 : γ ≤ 2 * π) (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ y ∈ Sec (D.fc_pt u v i) (D.fc_pt u v (i + 1) - D.fc_pt u v i) γ R,
      ∃ y' ∈ Sec (D.fc_pt u v (i + 1)) b (ccw b (-(D.fc_pt u v (i + 1) - D.fc_pt u v i))) ρ,
        SameFace D.K y y' := by
  set A := D.fc_pt u v i
  set B := D.fc_pt u v (i + 1)
  set a := B - A
  have hAB : A ≠ B := D.fc_pt_ne_of_ne huv (by omega) hi (by omega)
  have ha : a ≠ 0 := sub_ne_zero.2 hAB.symm
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  set t1 := min (1 / 3 : ℝ) (R / (2 * ‖a‖))
  set t2 := max (2 / 3 : ℝ) (1 - ρ / (2 * ‖a‖))
  have ht1 : 0 < t1 := lt_min (by norm_num) (by positivity)
  have ht12 : t1 < t2 := lt_of_le_of_lt (min_le_left _ _)
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hpos : 0 < ρ / (2 * ‖a‖) := by positivity
  have ht2 : t2 < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨ε, hε, hdisj⟩ := D.fc_strip_disjoint huv hi ht1 ht12 ht2
  have hR' : t1 * ‖a‖ < R := by
    calc t1 * ‖a‖ ≤ R / (2 * ‖a‖) * ‖a‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hna.le
      _ = R / 2 := by field_simp
      _ < R := by linarith
  have hρ' : (1 - t2) * ‖a‖ < ρ := by
    have : 1 - t2 ≤ ρ / (2 * ‖a‖) := by linarith [le_max_right (2 / 3 : ℝ) (1 - ρ / (2 * ‖a‖))]
    calc (1 - t2) * ‖a‖ ≤ ρ / (2 * ‖a‖) * ‖a‖ := mul_le_mul_of_nonneg_right this hna.le
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  obtain ⟨y, hyS, hyC⟩ := strip_meets_Sec_start (q := A) ha ht1.le ht12 hε hγ hγ2 hR'
  obtain ⟨y', hyS', hyC'⟩ := strip_meets_Sec_end (q := A) (b := b) ha ht2.le ht12 hε hρ'
  have hBA : A + a = B := by simp [a]
  rw [hBA] at hyC'
  exact ⟨y, hyC, y', hyC', sameFace_of_connected (isConnected_Strip A a ht12 hε).isPreconnected
    hdisj hyS hyS'⟩

/-- The bend sector on the left of a chain at an interior node misses the drawing. -/
theorem fc_bend_disjoint {u v : V} (huv : H.Adj u v) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 1 < (D.path u v).length) :
    ∃ R > 0, Disjoint (Sec (D.fc_pt u v i) (D.fc_pt u v (i + 1) - D.fc_pt u v i)
      (ccw (D.fc_pt u v (i + 1) - D.fc_pt u v i) (D.fc_pt u v (i - 1) - D.fc_pt u v i)) R) D.K := by
  obtain ⟨R, hR, hL⟩ := D.fc_node_local huv hi0 hi
  refine ⟨R, hR, Sec_disjoint hL (ccw_le _ _) ?_⟩
  intro c hc
  rcases hc with rfl | hc
  · exact ⟨sub_ne_zero.2 (D.fc_pt_ne_of_ne huv (by omega) (by omega) (by omega)), le_rfl⟩
  · rw [mem_singleton_iff] at hc; subst hc
    exact ⟨sub_ne_zero.2 (D.fc_pt_ne_of_ne huv (by omega) (by omega) (by omega)),
      by rw [ccw_self]; exact ccw_le _ _⟩

/-- Walking along the left side of the chain of `d` from any start sector at node `i` reaches the
corner after `phi d`. -/
theorem fc_walk (d : H.Dart) : ∀ (m i : ℕ), i + 2 + m = (D.path d.fst d.snd).length →
    ∀ {γ R : ℝ}, 0 < γ → γ ≤ 2 * π → 0 < R →
    Disjoint (Sec (D.fc_pt d.fst d.snd i) (D.fc_pt d.fst d.snd (i + 1) - D.fc_pt d.fst d.snd i) γ R) D.K →
    ∀ y ∈ Sec (D.fc_pt d.fst d.snd i) (D.fc_pt d.fst d.snd (i + 1) - D.fc_pt d.fst d.snd i) γ R,
    ∀ c, D.CornerPt (D.phi d) c → SameFace D.K y c
  | 0, i, hn, γ, R, hγ, hγ2, hR, hdisj, y, hy, c, hc => by
    have huv := d.adj
    obtain ⟨Rv, hRv, hdv⟩ := D.fc_corner_disjoint (D.phi d)
    obtain ⟨y1, hy1, y2, hy2, h12⟩ := D.fc_seg_link huv (i := i) (by omega)
      (D.dir (D.phi d).fst (D.phi d).snd) hγ hγ2 hR (half_pos hRv)
    have hlast : D.fc_pt d.fst d.snd (i + 1) = D.pos (D.phi d).fst := by
      rw [show i + 1 = (D.path d.fst d.snd).length - 1 by omega, D.fc_pt_last huv]; rfl
    have hgap : ccw (D.dir (D.phi d).fst (D.phi d).snd)
        (-(D.fc_pt d.fst d.snd (i + 1) - D.fc_pt d.fst d.snd i)) = D.gap (D.phi d) := by
      rw [D.fc_gap_phi]
      show _ = ccw (D.dir d.snd (D.phi d).snd) (D.dir d.snd d.fst)
      rw [D.fc_dir_rev_eq huv, show (D.path d.fst d.snd).length - 2 = i by omega,
        show (D.path d.fst d.snd).length - 1 = i + 1 by omega, neg_sub]; rfl
    rw [hgap, hlast] at hy2
    have hc2 := D.fc_cornerPt_of_mem (D.phi d) hdv hy2
    exact ((D.fc_sec_sameFace hγ hR hdisj hy hy1).trans h12).trans (D.cornerPt_sameFace hc2 hc)
  | m + 1, i, hn, γ, R, hγ, hγ2, hR, hdisj, y, hy, c, hc => by
    have huv := d.adj
    obtain ⟨R', hR', hd'⟩ := D.fc_bend_disjoint huv (i := i + 1) (by omega) (by omega)
    obtain ⟨y1, hy1, y2, hy2, h12⟩ := D.fc_seg_link huv (i := i) (by omega)
      (D.fc_pt d.fst d.snd (i + 1 + 1) - D.fc_pt d.fst d.snd (i + 1)) hγ hγ2 hR hR'
    rw [neg_sub] at hy2
    have hy2' : y2 ∈ Sec (D.fc_pt d.fst d.snd (i + 1))
        (D.fc_pt d.fst d.snd (i + 1 + 1) - D.fc_pt d.fst d.snd (i + 1))
        (ccw (D.fc_pt d.fst d.snd (i + 1 + 1) - D.fc_pt d.fst d.snd (i + 1))
          (D.fc_pt d.fst d.snd (i + 1 - 1) - D.fc_pt d.fst d.snd (i + 1))) R' := by
      simpa using hy2
    have ih := fc_walk d m (i + 1) (by omega) (ccw_pos _ _) (ccw_le _ _) hR' hd' y2 hy2' c hc
    exact ((D.fc_sec_sameFace hγ hR hdisj hy hy1).trans h12).trans ih

/-- The corner after `d` and the corner after `phi d` lie in the same face. -/
theorem fc_face_step' (d : H.Dart) {z z' : ℂ} (hz : D.CornerPt d z)
    (hz' : D.CornerPt (D.phi d) z') : SameFace D.K z z' := by
  have huv := d.adj
  have hl := D.path_len d.fst d.snd huv
  obtain ⟨R, hR, hdisj⟩ := D.fc_corner_disjoint d
  have hS : Sec (D.pos d.fst) (D.dir d.fst d.snd) (D.gap d) (R / 2) =
      Sec (D.fc_pt d.fst d.snd 0) (D.fc_pt d.fst d.snd (0 + 1) - D.fc_pt d.fst d.snd 0) (D.gap d) (R / 2) := by
    rw [D.fc_dir_eq huv, D.fc_pt_zero huv]
  obtain ⟨y, hy⟩ := (isConnected_Sec (D.pos d.fst) (D.dir d.fst d.snd) (D.fc_gap_pos d)
    (half_pos hR)).nonempty
  have hyc := D.fc_cornerPt_of_mem d hdisj hy
  rw [hS] at hy
  have hd2 : Disjoint (Sec (D.fc_pt d.fst d.snd 0) (D.fc_pt d.fst d.snd (0 + 1) - D.fc_pt d.fst d.snd 0)
      (D.gap d) (R / 2)) D.K := by
    rw [← hS]; exact hdisj.mono_left (fc_Sec_mono (by linarith))
  have := D.fc_walk d ((D.path d.fst d.snd).length - 2) 0 (by omega) (D.fc_gap_pos d) (D.fc_gap_le d)
    (half_pos hR) hd2 y hy z' hz'
  exact (D.cornerPt_sameFace hz hyc).trans this


/-! ### Points seeing the drawing -/

theorem fc_arg_eq_of_ccw_eq {a b c : ℂ} (h : ccw a b = ccw a c) : arg b = arg c := by
  have h1 := ccw_angle a b
  have h2 := ccw_angle a c
  rw [h, h2] at h1
  have : ((arg b : ℝ) : Real.Angle) = arg c := by
    have := congrArg (· + ((arg a : ℝ) : Real.Angle)) h1
    simpa [Real.Angle.coe_sub] using this.symm
  exact arg_coe_angle_eq_iff.1 this

theorem fc_seg_of_arg {q a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) (harg : arg a = arg c) {t : ℝ}
    (ht : 0 < t) (hle : t * ‖c‖ ≤ ‖a‖) : q + (t : ℂ) * c ∈ segment ℝ q (q + a) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hca : c = ((‖c‖ / ‖a‖ : ℝ) : ℂ) * a := by
    have h1 := Complex.norm_mul_exp_arg_mul_I a
    have h2 := Complex.norm_mul_exp_arg_mul_I c
    have hna' : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hna.ne'
    calc c = (‖c‖ : ℂ) * cexp (↑(arg c) * I) := h2.symm
      _ = ((‖c‖ / ‖a‖ : ℝ) : ℂ) * ((‖a‖ : ℂ) * cexp (↑(arg a) * I)) := by
        rw [harg]; push_cast; field_simp
      _ = _ := by rw [h1]
  rw [segment_eq_image']
  refine ⟨t * (‖c‖ / ‖a‖), ⟨by positivity, ?_⟩, ?_⟩
  · rw [← mul_div_assoc, div_le_one hna]; exact hle
  · simp only [add_sub_cancel_left, Complex.real_smul]
    conv_rhs => rw [hca]
    push_cast; ring

theorem fc_sees_sameFace {p z : ℂ} (hz : Sees D.K p z) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    SameFace D.K z (p + (t : ℂ) * (z - p)) := by
  set S := (fun s : ℝ => p + (s : ℂ) * (z - p)) '' Icc t 1
  have hS : IsPreconnected S := (isPreconnected_Icc).image _ (by fun_prop)
  have hSK : Disjoint S D.K := by
    rw [Set.disjoint_left]
    rintro w ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact hz.2 s (by linarith) hs1
  exact sameFace_of_connected hS hSK ⟨1, ⟨ht1, le_rfl⟩, by simp⟩ ⟨t, ⟨le_rfl, ht1⟩, rfl⟩

/-- Near an interior node, a direction not along the chain enters one of the two bend sectors,
and from there a fc_walk reaches an end corner. -/
theorem fc_node_case (d : H.Dart) {i : ℕ} (hi0 : 0 < i) (hi : i + 1 < (D.path d.fst d.snd).length)
    {c : ℂ} (hc0 : c ≠ 0)
    (hsees : ∀ t : ℝ, 0 < t → t ≤ 1 → D.fc_pt d.fst d.snd i + (t : ℂ) * c ∉ D.K) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ c', (Sees D.K (D.pos d.fst) c' ∨ Sees D.K (D.pos d.snd) c') ∧
      SameFace D.K (D.fc_pt d.fst d.snd i + (t : ℂ) * c) c' := by
  have huv := d.adj
  set n := (D.path d.fst d.snd).length with hn
  set q := D.fc_pt d.fst d.snd i
  set ap := D.fc_pt d.fst d.snd (i + 1) - q
  set am := D.fc_pt d.fst d.snd (i - 1) - q
  have hap : ap ≠ 0 := sub_ne_zero.2 (D.fc_pt_ne_of_ne huv (by omega) (by omega) (by omega))
  have ham : am ≠ 0 := sub_ne_zero.2 (D.fc_pt_ne_of_ne huv (by omega) (by omega) (by omega))
  obtain ⟨R1, hR1, hd1⟩ := D.fc_bend_disjoint huv hi0 hi
  have hlen' : (D.path d.symm.fst d.symm.snd).length = n := D.fc_len_rev _ _
  obtain ⟨R2, hR2, hd2⟩ := D.fc_bend_disjoint d.symm.adj (i := n - 1 - i) (by omega) (by omega)
  have eq0 : D.fc_pt d.symm.fst d.symm.snd (n - 1 - i) = q := by
    show D.fc_pt d.snd d.fst _ = _
    rw [D.fc_pt_rev (x := d.fst) (y := d.snd) (by omega)]; congr 1; omega
  have eqp : D.fc_pt d.symm.fst d.symm.snd (n - 1 - i + 1) = D.fc_pt d.fst d.snd (i - 1) := by
    show D.fc_pt d.snd d.fst _ = _
    rw [D.fc_pt_rev (x := d.fst) (y := d.snd) (by omega)]; congr 1; omega
  have eqm : D.fc_pt d.symm.fst d.symm.snd (n - 1 - i - 1) = D.fc_pt d.fst d.snd (i + 1) := by
    show D.fc_pt d.snd d.fst _ = _
    rw [D.fc_pt_rev (x := d.fst) (y := d.snd) (by omega)]; congr 1; omega
  rw [eq0, eqp, eqm] at hd2
  have hnc : 0 < ‖c‖ := norm_pos_iff.2 hc0
  set Rm := min R1 (min R2 (min ‖ap‖ ‖am‖))
  have hRm : 0 < Rm := lt_min hR1 (lt_min hR2 (lt_min (norm_pos_iff.2 hap) (norm_pos_iff.2 ham)))
  set t := min 1 (Rm / (2 * ‖c‖))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htc : t * ‖c‖ < Rm := by
    calc t * ‖c‖ ≤ Rm / (2 * ‖c‖) * ‖c‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hnc.le
      _ = Rm / 2 := by field_simp
      _ < Rm := by linarith
  have h1 : t * ‖c‖ < R1 := lt_of_lt_of_le htc (min_le_left _ _)
  have h2 : t * ‖c‖ < R2 := lt_of_lt_of_le htc ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : t * ‖c‖ < ‖ap‖ :=
    lt_of_lt_of_le htc ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : t * ‖c‖ < ‖am‖ :=
    lt_of_lt_of_le htc ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hw := hsees t ht0 ht1
  have htc0 : (t : ℂ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast ht0.ne') hc0
  have hntc : ‖(t : ℂ) * c‖ = t * ‖c‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  refine ⟨t, ht0, ht1, ?_⟩
  -- the segments adjacent to `q` lie in `K`
  have segp : segment ℝ q (q + ap) ⊆ D.K := by
    rw [show q + ap = D.fc_pt d.fst d.snd (i + 1) by simp [ap]]
    exact fun w hw => D.mem_K_of_mem_cpoly huv (D.fc_seg_sub_cpoly hi hw)
  have segm : segment ℝ q (q + am) ⊆ D.K := by
    rw [show q + am = D.fc_pt d.fst d.snd (i - 1) by simp [am], segment_symm]
    intro w hw
    have hw' : w ∈ segment ℝ (D.fc_pt d.fst d.snd (i - 1)) (D.fc_pt d.fst d.snd (i - 1 + 1)) := by
      rw [show i - 1 + 1 = i by omega]; exact hw
    exact D.mem_K_of_mem_cpoly huv
      (D.fc_seg_sub_cpoly (x := d.fst) (y := d.snd) (i := i - 1) (by omega) hw')
  rcases lt_trichotomy (ccw ap c) (ccw ap am) with hlt | heq | hgt
  · -- left bend sector of `d`
    have hmem : q + (t : ℂ) * c ∈ Sec q ap (ccw ap am) R1 := by
      rw [mem_Sec_iff htc0 (ccw_le _ _), ccw_smul_right _ _ ht0, hntc]; exact ⟨hlt, h1⟩
    obtain ⟨c', hc'⟩ := D.exists_cornerPt (D.phi d)
    refine ⟨c', Or.inr (by have := D.cornerPt_sees hc'; exact this), ?_⟩
    exact D.fc_walk d (n - 2 - i) i (by omega) (ccw_pos _ _) (ccw_le _ _) hR1 hd1 _ hmem c' hc'
  · exfalso
    exact hw (segm (fc_seg_of_arg ham hc0 (fc_arg_eq_of_ccw_eq heq).symm ht0 h4.le))
  · by_cases h2pi : ccw ap c = 2 * π
    · exact absurd (segp (fc_seg_of_arg hap hc0 (ccw_eq_two_pi_iff.1 h2pi) ht0 h3.le)) hw
    · have hlt2 : ccw ap c < 2 * π := lt_of_le_of_ne (ccw_le _ _) h2pi
      have hne : arg ap ≠ arg am := by
        intro he; rw [ccw_eq_two_pi_iff.2 he] at hgt; linarith
      have hsw := ccw_add_swap hne
      have hY : ccw am c < ccw am ap := by
        by_cases hs : ccw ap am + ccw am c ≤ 2 * π
        · have := ccw_add ap am c hs; linarith
        · have := ccw_add' ap am c (not_le.1 hs); linarith [ccw_le am c]
      have hmem : q + (t : ℂ) * c ∈ Sec q am (ccw am ap) R2 := by
        rw [mem_Sec_iff htc0 (ccw_le _ _), ccw_smul_right _ _ ht0, hntc]; exact ⟨hY, h2⟩
      obtain ⟨c', hc'⟩ := D.exists_cornerPt (D.phi d.symm)
      refine ⟨c', Or.inl (by have := D.cornerPt_sees hc'; exact this), ?_⟩
      have hd2' : Disjoint (Sec (D.fc_pt d.symm.fst d.symm.snd (n - 1 - i))
          (D.fc_pt d.symm.fst d.symm.snd (n - 1 - i + 1) - D.fc_pt d.symm.fst d.symm.snd (n - 1 - i))
          (ccw am ap) R2) D.K := by
        rw [eq0, eqp]; exact hd2
      have hmem' : q + (t : ℂ) * c ∈ Sec (D.fc_pt d.symm.fst d.symm.snd (n - 1 - i))
          (D.fc_pt d.symm.fst d.symm.snd (n - 1 - i + 1) - D.fc_pt d.symm.fst d.symm.snd (n - 1 - i))
          (ccw am ap) R2 := by
        rw [eq0, eqp]; exact hmem
      exact D.fc_walk d.symm (i - 1) (n - 1 - i) (by omega) (ccw_pos _ _) (ccw_le _ _) hR2 hd2'
        _ hmem' c' hc'


/-- The sector at the far end of segment `j` (ending along it) links to the end corner. -/
theorem fc_end_link (d : H.Dart) {j : ℕ} (hj : j + 1 < (D.path d.fst d.snd).length) :
    ∃ b : ℂ, ∃ ρ > 0, ∀ y' ∈ Sec (D.fc_pt d.fst d.snd (j + 1)) b
      (ccw b (-(D.fc_pt d.fst d.snd (j + 1) - D.fc_pt d.fst d.snd j))) ρ,
      ∃ c', Sees D.K (D.pos d.snd) c' ∧ SameFace D.K y' c' := by
  have huv := d.adj
  by_cases hlast : j + 2 = (D.path d.fst d.snd).length
  · obtain ⟨Rv, hRv, hdv⟩ := D.fc_corner_disjoint (D.phi d)
    refine ⟨D.dir (D.phi d).fst (D.phi d).snd, Rv / 2, half_pos hRv, ?_⟩
    intro y' hy'
    have hl : D.fc_pt d.fst d.snd (j + 1) = D.pos (D.phi d).fst := by
      rw [show j + 1 = (D.path d.fst d.snd).length - 1 by omega, D.fc_pt_last huv]; rfl
    have hgap : ccw (D.dir (D.phi d).fst (D.phi d).snd)
        (-(D.fc_pt d.fst d.snd (j + 1) - D.fc_pt d.fst d.snd j)) = D.gap (D.phi d) := by
      rw [D.fc_gap_phi]
      show _ = ccw (D.dir d.snd (D.phi d).snd) (D.dir d.snd d.fst)
      rw [D.fc_dir_rev_eq huv, show (D.path d.fst d.snd).length - 2 = j by omega,
        show (D.path d.fst d.snd).length - 1 = j + 1 by omega, neg_sub]; rfl
    rw [hgap, hl] at hy'
    have hc := D.fc_cornerPt_of_mem (D.phi d) hdv hy'
    have hs := D.cornerPt_sees hc
    exact ⟨y', hs, hs.2 1 one_pos le_rfl |> fun h => ⟨by simpa using h, by simpa using h, rfl⟩⟩
  · obtain ⟨R', hR', hd'⟩ := D.fc_bend_disjoint huv (i := j + 1) (by omega) (by omega)
    refine ⟨D.fc_pt d.fst d.snd (j + 1 + 1) - D.fc_pt d.fst d.snd (j + 1), R', hR', ?_⟩
    intro y' hy'
    rw [neg_sub] at hy'
    have hy'' : y' ∈ Sec (D.fc_pt d.fst d.snd (j + 1))
        (D.fc_pt d.fst d.snd (j + 1 + 1) - D.fc_pt d.fst d.snd (j + 1))
        (ccw (D.fc_pt d.fst d.snd (j + 1 + 1) - D.fc_pt d.fst d.snd (j + 1))
          (D.fc_pt d.fst d.snd (j + 1 - 1) - D.fc_pt d.fst d.snd (j + 1))) R' := by
      simpa using hy'
    obtain ⟨c', hc'⟩ := D.exists_cornerPt (D.phi d)
    exact ⟨c', by have := D.cornerPt_sees hc'; exact this,
      D.fc_walk d ((D.path d.fst d.snd).length - 3 - j) (j + 1) (by omega) (ccw_pos _ _)
        (ccw_le _ _) hR' hd' y' hy'' c' hc'⟩

/-- A point just to the left of the interior of a segment reaches the end corner. -/
theorem fc_seg_case (d : H.Dart) {j : ℕ} (hj : j + 1 < (D.path d.fst d.snd).length)
    {τ α β : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hβ : 0 < β) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ c', Sees D.K (D.pos d.snd) c' ∧
      SameFace D.K (D.fc_pt d.fst d.snd j + (τ : ℂ) * (D.fc_pt d.fst d.snd (j + 1) - D.fc_pt d.fst d.snd j)
        + (t : ℂ) * (((α : ℂ) + (β : ℂ) * I) *
          (D.fc_pt d.fst d.snd (j + 1) - D.fc_pt d.fst d.snd j))) c' := by
  have huv := d.adj
  set A := D.fc_pt d.fst d.snd j
  set B := D.fc_pt d.fst d.snd (j + 1)
  set a := B - A
  have hAB : A ≠ B := D.fc_pt_ne_of_ne huv (by omega) hj (by omega)
  have ha : a ≠ 0 := sub_ne_zero.2 hAB.symm
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  obtain ⟨b, ρ, hρ, hlink⟩ := D.fc_end_link d hj
  set t1 := τ / 2
  set t2 := max ((1 + τ) / 2) (1 - ρ / (2 * ‖a‖))
  have hpos : 0 < ρ / (2 * ‖a‖) := by positivity
  have ht1 : 0 < t1 := by positivity
  have ht12 : t1 < t2 := lt_of_lt_of_le (by simp only [t1]; linarith) (le_max_left _ _)
  have ht2 : t2 < 1 := max_lt (by linarith) (by linarith)
  obtain ⟨ε, hε, hdisj⟩ := D.fc_strip_disjoint huv hj ht1 ht12 ht2
  have hρ' : (1 - t2) * ‖a‖ < ρ := by
    have : 1 - t2 ≤ ρ / (2 * ‖a‖) := by
      linarith [le_max_right ((1 + τ) / 2) (1 - ρ / (2 * ‖a‖))]
    calc (1 - t2) * ‖a‖ ≤ ρ / (2 * ‖a‖) * ‖a‖ := mul_le_mul_of_nonneg_right this hna.le
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  obtain ⟨y', hyS', hyC'⟩ := strip_meets_Sec_end (q := A) (b := b) ha ht2.le ht12 hε hρ'
  have hBA : A + a = B := by simp [a]
  rw [hBA] at hyC'
  obtain ⟨c', hc's, hc'f⟩ := hlink y' hyC'
  set κ := min τ (1 - τ) / 2
  have hκ : 0 < κ := by positivity
  set t := min 1 (min (ε / (2 * β)) (κ / (|α| + 1)))
  have ht0 : 0 < t := lt_min one_pos (lt_min (by positivity) (by positivity))
  have htle : t ≤ 1 := min_le_left _ _
  have htb : t * β ≤ ε / 2 := by
    have : t ≤ ε / (2 * β) := (min_le_right _ _).trans (min_le_left _ _)
    calc t * β ≤ ε / (2 * β) * β := mul_le_mul_of_nonneg_right this hβ.le
      _ = ε / 2 := by field_simp
  have hta : t * |α| < κ := by
    have : t ≤ κ / (|α| + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : t * (|α| + 1) ≤ κ := by
      rw [le_div_iff₀ (by positivity)] at this; exact this
    nlinarith
  have hκτ : κ ≤ τ / 2 := by simp only [κ]; linarith [min_le_left τ (1 - τ)]
  have hκτ' : κ ≤ (1 - τ) / 2 := by simp only [κ]; linarith [min_le_right τ (1 - τ)]
  have hα1 : -(t * |α|) ≤ t * α := by
    have := neg_abs_le α; nlinarith
  have hα2 : t * α ≤ t * |α| := by have := le_abs_self α; nlinarith
  refine ⟨t, ht0, htle, c', hc's, ?_⟩
  have hmem : A + (τ : ℂ) * a + (t : ℂ) * (((α : ℂ) + (β : ℂ) * I) * a) ∈ Strip A a t1 t2 ε := by
    refine ⟨⟨τ + t * α, t * β⟩, ⟨⟨?_, ?_⟩, ⟨by positivity, by linarith⟩⟩, ?_⟩
    · simp only [t1]; linarith
    · linarith [le_max_left ((1 + τ) / 2) (1 - ρ / (2 * ‖a‖))]
    · simp only; push_cast; ring
  exact (sameFace_of_connected (isConnected_Strip A a ht12 hε).isPreconnected hdisj hmem
    hyS').trans hc'f


/-- The corner after `d` and the corner after `phi d` lie in the same face. -/
theorem face_step (d : H.Dart) {z z' : ℂ} (hz : D.CornerPt d z) (hz' : D.CornerPt (D.phi d) z') :
    SameFace D.K z z' :=
  D.fc_face_step' d hz hz'

/-- A point seeing a point `p` of the drawing lies in the same face as a point seeing some end
vertex of an edge (or vertex) containing `p`. -/
theorem seen_point {p z : ℂ} (hp : p ∈ D.K) (hz : Sees D.K p z) :
    ∃ u : V, (p = D.pos u ∨ ∃ v, H.Adj u v ∧ p ∈ cpoly (D.path u v)) ∧
      ∃ c, Sees D.K (D.pos u) c ∧ SameFace D.K z c := by
  have hzK : z ∉ D.K := by have := hz.2 1 one_pos le_rfl; simpa using this
  by_cases hpv : ∃ w, p = D.pos w
  · obtain ⟨w, rfl⟩ := hpv
    exact ⟨w, Or.inl rfl, z, hz, hzK, hzK, rfl⟩
  push Not at hpv
  rcases D.fc_K_pieces hp with ⟨s, hadj, hj, hps⟩ | ⟨w, rfl⟩
  swap
  · exact absurd rfl (hpv w)
  set x := s.1.1
  set y := s.1.2
  set j := s.2.1
  set d : H.Dart := ⟨(x, y), hadj⟩ with hd
  have hj2 : j + 1 < (D.path x y).length := hj
  have hpc : p ∈ cpoly (D.path x y) := D.fc_seg_sub_cpoly hj hps
  have finish : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ c', (Sees D.K (D.pos x) c' ∨ Sees D.K (D.pos y) c') →
      SameFace D.K (p + (t : ℂ) * (z - p)) c' →
      ∃ u : V, (p = D.pos u ∨ ∃ v, H.Adj u v ∧ p ∈ cpoly (D.path u v)) ∧
        ∃ c, Sees D.K (D.pos u) c ∧ SameFace D.K z c := by
    intro t ht0 ht1 c' hc' hf
    have hf' := (D.fc_sees_sameFace hz ht0 ht1).trans hf
    rcases hc' with h | h
    · exact ⟨x, Or.inr ⟨y, hadj, hpc⟩, c', h, hf'⟩
    · exact ⟨y, Or.inr ⟨x, hadj.symm, (D.fc_cpoly_rev hadj).2 hpc⟩, c', h, hf'⟩
  have hsees : ∀ t : ℝ, 0 < t → t ≤ 1 → p + (t : ℂ) * (z - p) ∉ D.K := hz.2
  have hc0 : z - p ≠ 0 := sub_ne_zero.2 hz.1
  have hl := D.path_len x y hadj
  by_cases hA : p = D.fc_pt x y j
  · have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact absurd (hA.trans (by rw [h0]; exact D.fc_pt_zero hadj)) (hpv x)
      · exact h0
    have hq : D.fc_pt d.fst d.snd j = p := hA.symm
    obtain ⟨t, ht0, ht1, c', hc', hf⟩ := D.fc_node_case d (i := j) hj0 hj hc0
      (fun t h0 h1 => by rw [hq]; exact hsees t h0 h1)
    rw [hq] at hf
    exact finish t ht0 ht1 c' hc' hf
  by_cases hB : p = D.fc_pt x y (j + 1)
  · have hjn : j + 1 + 1 < (D.path x y).length := by
      by_contra hcon
      have : j + 1 = (D.path x y).length - 1 := by omega
      exact hpv y (hB.trans (by rw [this]; exact D.fc_pt_last hadj))
    have hq : D.fc_pt d.fst d.snd (j + 1) = p := hB.symm
    obtain ⟨t, ht0, ht1, c', hc', hf⟩ := D.fc_node_case d (i := j + 1) (by omega) hjn hc0
      (fun t h0 h1 => by rw [hq]; exact hsees t h0 h1)
    rw [hq] at hf
    exact finish t ht0 ht1 c' hc' hf
  -- interior point of the segment
  set A := D.fc_pt x y j
  set B := D.fc_pt x y (j + 1)
  set a := B - A
  have hAB : A ≠ B := D.fc_pt_ne_of_ne hadj (by omega) hj (by omega)
  have ha : a ≠ 0 := sub_ne_zero.2 hAB.symm
  obtain ⟨τ, hτ0, hτ1, hpτ⟩ := fc_mem_segment_iff_param hps
  have hτ0' : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [hpτ, ← h]; simp) hA
  have hτ1' : τ < 1 := by
    rcases hτ1.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [hpτ, h]; simp) hB
  set w := (z - p) / a
  have hcw : z - p = ((w.re : ℂ) + (w.im : ℂ) * I) * a := by
    rw [Complex.re_add_im]; simp [w, div_mul_cancel₀ _ ha]
  rcases lt_trichotomy w.im 0 with hβ | hβ | hβ
  · -- right side: the left side of the reversed chain
    have hlen := D.fc_len_rev x y
    have hj' : (D.path x y).length - 2 - j + 1 < (D.path d.symm.fst d.symm.snd).length := by
      show _ < (D.path y x).length; omega
    obtain ⟨t, ht0, ht1, c', hc', hf⟩ := D.fc_seg_case d.symm hj' (τ := 1 - τ) (α := -w.re)
      (β := -w.im) (by linarith) (by linarith) (by linarith)
    have e1 : D.fc_pt d.symm.fst d.symm.snd ((D.path x y).length - 2 - j) = B := by
      show D.fc_pt y x _ = _
      rw [D.fc_pt_rev (by omega)]; congr 1; omega
    have e2 : D.fc_pt d.symm.fst d.symm.snd ((D.path x y).length - 2 - j + 1) = A := by
      show D.fc_pt y x _ = _
      rw [D.fc_pt_rev (by omega)]; congr 1; omega
    rw [e1, e2] at hf
    have e : B + ((1 - τ : ℝ) : ℂ) * (A - B) + (t : ℂ) * (((-w.re : ℝ) + ((-w.im : ℝ) : ℂ) * I) *
        (A - B)) = p + (t : ℂ) * (z - p) := by
      rw [hcw, hpτ]; push_cast; ring
    rw [e] at hf
    exact finish t ht0 ht1 c' (Or.inl hc') hf
  · -- along the segment: impossible
    exfalso
    set α := w.re
    set κ := min τ (1 - τ)
    have hκ : 0 < κ := lt_min hτ0' (by linarith)
    set t := min 1 (κ / (|α| + 1))
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hta : t * |α| < κ := by
      have : t ≤ κ / (|α| + 1) := min_le_right _ _
      have h2 : t * (|α| + 1) ≤ κ := by rw [le_div_iff₀ (by positivity)] at this; exact this
      nlinarith
    have h1 := neg_abs_le α
    have h2 := le_abs_self α
    have hk1 := min_le_left τ (1 - τ)
    have hk2 := min_le_right τ (1 - τ)
    apply hsees t ht0 ht1
    apply D.mem_K_of_mem_cpoly hadj
    apply D.fc_seg_sub_cpoly hj
    rw [segment_eq_image']
    refine ⟨τ + t * α, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp only [Complex.real_smul]
    rw [hcw, hpτ, hβ]; push_cast; ring
  · obtain ⟨t, ht0, ht1, c', hc', hf⟩ := D.fc_seg_case d hj (τ := τ) (α := w.re) (β := w.im)
      hτ0' hτ1' hβ
    have e : D.fc_pt d.fst d.snd j + (τ : ℂ) * (D.fc_pt d.fst d.snd (j + 1) - D.fc_pt d.fst d.snd j) +
        (t : ℂ) * (((w.re : ℂ) + (w.im : ℂ) * I) * (D.fc_pt d.fst d.snd (j + 1) - D.fc_pt d.fst d.snd j))
        = p + (t : ℂ) * (z - p) := by
      show A + (τ : ℂ) * (B - A) + (t : ℂ) * (((w.re : ℂ) + (w.im : ℂ) * I) * (B - A)) = _
      rw [hcw, hpτ]
    rw [e] at hf
    exact finish t ht0 ht1 c' (Or.inr hc') hf

end PDraw

end WSPlanar
end

-- ===== from Solutions/PL/Arc.lean =====
section
/-! # Arcs through a face -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Complex Set Real Classical

namespace WSPlanar

open Schoenflies

/-- The standard isometry `ℂ ≃ Plane`. -/
noncomputable def eP : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

theorem eP_segment (a b : ℂ) : eP '' segment ℝ a b = segment ℝ (eP a) (eP b) := by
  simpa using image_segment ℝ (eP.toLinearEquiv.toLinearMap.toAffineMap) a b

theorem eP_cpoly : ∀ l : List ℂ, eP '' cpoly l = poly (l.map eP)
  | [] => by simp [cpoly]
  | [v] => by simp [cpoly]
  | u :: v :: rest => by
    have ih := eP_cpoly (v :: rest)
    simp only [cpoly, image_union, eP_segment, List.map_cons] at ih ⊢
    rw [ih]; rfl

theorem mem_cpoly_map_symm (ws : List Plane) (q : ℂ) :
    q ∈ cpoly (ws.map eP.symm) ↔ eP q ∈ poly ws := by
  have h := eP_cpoly (ws.map eP.symm)
  rw [List.map_map] at h
  have hid : (⇑eP ∘ ⇑eP.symm) = id := by funext p; simp
  rw [hid, List.map_id] at h
  rw [← h, eP.injective.mem_set_image]

theorem mem_segment_of_eP {a b q : ℂ} (h : eP q ∈ segment ℝ (eP a) (eP b)) :
    q ∈ segment ℝ a b := by
  rw [← eP_segment] at h; exact eP.injective.mem_set_image.1 h

theorem isCompact_segmentC (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]; exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem eq_of_sees_of_mem {K : Set ℂ} {a c q : ℂ} (hs : Sees K a c) (hq : q ∈ segment ℝ a c)
    (hqK : q ∈ K) : q = a := by
  rw [segment_eq_image'] at hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq
  rcases ht0.eq_or_lt with rfl | ht
  · simp
  · exact absurd (by simpa [Complex.real_smul] using hqK) (hs.2 t ht ht1)

theorem carc_of_isArcBetween {ws : List Plane} {x y : ℂ}
    (h : IsArcBetween (poly ws) (eP x) (eP y)) : CArc (cpoly (ws.map eP.symm)) x y := by
  obtain ⟨f, hc, hi, himg, h0, h1⟩ := h
  refine ⟨eP.symm ∘ f, eP.symm.continuous.comp_continuousOn hc,
    eP.symm.injective.comp_injOn hi, ?_, by simp [h0], by simp [h1]⟩
  ext q
  rw [mem_cpoly_map_symm, ← himg, image_comp]
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa using hp
  · intro hq; exact ⟨eP q, hq, by simp⟩

/-- Two points of a closed set `K` seen from the same face are joined by a polygonal arc meeting
`K` only at its ends; near each end the arc runs along the segment to the seeing point. -/
theorem face_arc {K : Set ℂ} (hK : IsClosed K) {x y z w : ℂ} (hxK : x ∈ K) (hyK : y ∈ K)
    (hx : Sees K x z) (hy : Sees K y w) (hzw : SameFace K z w) (hxy : x ≠ y) :
    ∃ l : List ℂ, l.head? = some x ∧ l.getLast? = some y ∧ CArc (cpoly l) x y ∧
      (∀ q ∈ cpoly l, q ∈ K → q = x ∨ q = y) ∧
      (∃ δ > 0, ∀ q ∈ cpoly l, ‖q - x‖ < δ → q ∈ segment ℝ x z) ∧
      (∃ δ > 0, ∀ q ∈ cpoly l, ‖q - y‖ < δ → q ∈ segment ℝ y w) := by
  set U := connectedComponentIn Kᶜ z with hU
  have hUo : IsOpen U := hK.isOpen_compl.connectedComponentIn
  have hUc : IsPreconnected U := isPreconnected_connectedComponentIn
  have hzU : z ∈ U := mem_connectedComponentIn hzw.1
  have hwU : w ∈ U := by rw [hU, hzw.2.2]; exact mem_connectedComponentIn hzw.2.1
  have hUK : U ⊆ Kᶜ := connectedComponentIn_subset _ _
  obtain ⟨vs, hvs, hvsU, hh, hl⟩ := exists_poly_of_isPreconnected' (Ω := eP '' U)
    (eP.toHomeomorph.isOpenMap _ hUo) (hUc.image _ eP.continuous.continuousOn)
    ⟨z, hzU, rfl⟩ ⟨w, hwU, rfl⟩
  set X := segment ℝ (eP x) (eP z) ∪ poly vs ∪ segment ℝ (eP w) (eP y) with hX
  have hz' : eP z ∈ poly vs := hh ▸ head_mem_poly hvs
  have hw' : eP w ∈ poly vs := hl ▸ getLast_mem_poly hvs
  have hpolyX : IsPolygonal X :=
    IsPolygonal.union (IsPolygonal.union (isPolygonal_segment _ _) ⟨vs, rfl⟩
      ⟨eP z, right_mem_segment ℝ _ _, hz'⟩) (isPolygonal_segment _ _)
      ⟨eP w, Or.inr hw', left_mem_segment ℝ _ _⟩
  have hconnX : IsPreconnected X :=
    (((convex_segment _ _).isPreconnected.union (eP z) (right_mem_segment ℝ _ _) hz'
      (isConnected_poly hvs).isPreconnected).union (eP w) (Or.inr hw')
      (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected)
  obtain ⟨ws, hws, hwh, hwl, hwsX, harc⟩ := exists_simple_poly_of_isPolygonal hpolyX hconnX
    (eP.injective.ne hxy) (Or.inl (Or.inl (left_mem_segment ℝ _ _)))
    (Or.inr (right_mem_segment ℝ _ _))
  set Pc := eP.symm '' poly vs with hPc
  have hPcK : Pc ⊆ Kᶜ := by
    rintro q ⟨p, hp, rfl⟩
    obtain ⟨q', hq', rfl⟩ := hvsU hp
    exact hUK (by simpa using hq')
  have hcls : ∀ q ∈ cpoly (ws.map eP.symm),
      q ∈ segment ℝ x z ∨ q ∈ Pc ∨ q ∈ segment ℝ y w := by
    intro q hq
    rw [mem_cpoly_map_symm] at hq
    rcases hwsX hq with (h | h) | h
    · exact Or.inl (mem_segment_of_eP h)
    · exact Or.inr (Or.inl ⟨eP q, h, by simp⟩)
    · exact Or.inr (Or.inr (segment_symm ℝ y w ▸ mem_segment_of_eP h))
  have hPcc : IsClosed Pc := ((isCompact_poly vs).image eP.symm.continuous).isClosed
  refine ⟨ws.map eP.symm, ?_, ?_, carc_of_isArcBetween harc, ?_, ?_, ?_⟩
  · cases ws with
    | nil => exact absurd rfl hws
    | cons a t => simp only [List.head_cons] at hwh; simp [hwh]
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast hws, hwl]; simp
  · intro q hq hqK
    rcases hcls q hq with h | h | h
    · exact Or.inl (eq_of_sees_of_mem hx h hqK)
    · exact absurd hqK (hPcK h)
    · exact Or.inr (eq_of_sees_of_mem hy h hqK)
  · have hxC : x ∉ Pc ∪ segment ℝ y w := by
      rintro (h | h)
      · exact hPcK h hxK
      · exact hxy (eq_of_sees_of_mem hy h hxK)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (hPcc.union (isCompact_segmentC y w).isClosed).isOpen_compl x hxC
    refine ⟨δ, hδ, fun q hq hqx => ?_⟩
    have hqb : q ∈ Metric.ball x δ := by rw [Metric.mem_ball, dist_eq_norm]; exact hqx
    rcases hcls q hq with h | h | h
    · exact h
    · exact absurd (Or.inl h) (hball hqb)
    · exact absurd (Or.inr h) (hball hqb)
  · have hyC : y ∉ Pc ∪ segment ℝ x z := by
      rintro (h | h)
      · exact hPcK h hyK
      · exact hxy (eq_of_sees_of_mem hx h hyK).symm
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (hPcc.union (isCompact_segmentC x z).isClosed).isOpen_compl y hyC
    refine ⟨δ, hδ, fun q hq hqy => ?_⟩
    have hqb : q ∈ Metric.ball y δ := by rw [Metric.mem_ball, dist_eq_norm]; exact hqy
    rcases hcls q hq with h | h | h
    · exact absurd (Or.inr h) (hball hqb)
    · exact absurd (Or.inl h) (hball hqb)
    · exact h

end WSPlanar
end

-- ===== from Solutions/PL/Cross.lean =====
section
/-! # No crossing diagonals on a face walk -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Complex Set Real Classical

namespace WSPlanar

namespace CrossAux

/-- The identification of `ℂ` with the Euclidean plane. -/
noncomputable abbrev E : ℂ ≃ₗᵢ[ℝ] Schoenflies.Plane := Complex.orthonormalBasisOneI.repr

theorem ccw_sub {a b c : ℂ} (h : ccw a b < ccw a c) : ccw b c = ccw a c - ccw a b := by
  by_cases hs : ccw a b + ccw b c ≤ 2 * π
  · rw [ccw_add a b c hs]; ring
  · push Not at hs
    have := ccw_add' a b c hs
    linarith [ccw_le b c]

theorem cpoly_image : ∀ l : List ℂ, (E : ℂ → Schoenflies.Plane) '' cpoly l =
    Schoenflies.poly (l.map E)
  | [] => by simp [cpoly, Schoenflies.poly]
  | [v] => by simp [cpoly, Schoenflies.poly]
  | u :: v :: rest => by
    have ih := cpoly_image (v :: rest)
    simp only [List.map_cons] at ih ⊢
    rw [cpoly, image_union, ih, Schoenflies.poly]
    congr 1
    have := image_segment ℝ (E.toLinearEquiv.toLinearMap.toAffineMap) u v
    simpa using this

theorem carc_isArcBetween {A : Set ℂ} {p q : ℂ} (h : CArc A p q) :
    Schoenflies.IsArcBetween ((E : ℂ → Schoenflies.Plane) '' A) (E p) (E q) := by
  obtain ⟨f, hc, hi, himg, h0, h1⟩ := h
  refine ⟨E ∘ f, E.continuous.comp_continuousOn hc, E.injective.injOn.comp hi (mapsTo_univ _ _),
    ?_, by simp [h0], by simp [h1]⟩
  rw [image_comp]; exact congrArg _ himg

theorem carc_preconnected {A : Set ℂ} {p q : ℂ} (h : CArc A p q) : IsPreconnected A := by
  obtain ⟨f, hc, -, himg, -, -⟩ := h
  rw [← himg]; exact isPreconnected_Icc.image f hc

theorem carc_left_mem {A : Set ℂ} {p q : ℂ} (h : CArc A p q) : p ∈ A := by
  obtain ⟨f, -, -, himg, h0, -⟩ := h
  rw [← himg, ← h0]; exact mem_image_of_mem f (left_mem_Icc.2 zero_le_one)

theorem carc_right_mem {A : Set ℂ} {p q : ℂ} (h : CArc A p q) : q ∈ A := by
  obtain ⟨f, -, -, himg, -, h1⟩ := h
  rw [← himg, ← h1]; exact mem_image_of_mem f (right_mem_Icc.2 zero_le_one)

/-- An arc minus its first end is preconnected. -/
theorem carc_tail {A : Set ℂ} {p q : ℂ} (h : CArc A p q) : IsPreconnected (A \ {p}) := by
  obtain ⟨f, hc, hi, himg, h0, -⟩ := h
  have : A \ {p} = f '' Ioc 0 1 := by
    ext z; constructor
    · rintro ⟨hz, hzp⟩
      rw [← himg] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
      rintro rfl; exact hzp h0
    · rintro ⟨t, ht, rfl⟩
      refine ⟨himg ▸ mem_image_of_mem f (Ioc_subset_Icc_self ht), ?_⟩
      intro hfp
      have := hi (Ioc_subset_Icc_self ht) (left_mem_Icc.2 zero_le_one) (hfp.trans h0.symm)
      exact ht.1.ne' this
  rw [this]
  exact isPreconnected_Ioc.image f (hc.mono Ioc_subset_Icc_self)

/-- Regions of a separating curve, pulled back to `ℂ`. -/
theorem regions {J : Set ℂ} (hJ : Schoenflies.IsSeparating ((E : ℂ → Schoenflies.Plane) '' J)) :
    ∃ In Out : Set ℂ, IsOpen In ∧ IsOpen Out ∧ Disjoint In Out ∧ In ∪ Out = Jᶜ ∧
      ∀ p ∈ J, p ∈ closure In ∧ p ∈ closure Out := by
  set Eh : ℂ ≃ₜ Schoenflies.Plane := E.toHomeomorph
  have hE : (Eh : ℂ → Schoenflies.Plane) = E := rfl
  refine ⟨E ⁻¹' Schoenflies.inside (E '' J), E ⁻¹' Schoenflies.outside (E '' J),
    hJ.isOpen_inside.preimage E.continuous, hJ.isOpen_outside.preimage E.continuous,
    Schoenflies.disjoint_inside_outside.preimage _, ?_, ?_⟩
  · rw [← preimage_union, Schoenflies.inside_union_outside, preimage_compl,
      E.injective.preimage_image]
  · intro p hp
    have hEp : E p ∈ E '' J := mem_image_of_mem _ hp
    constructor
    · rw [← hE, ← Eh.preimage_closure, hE]
      exact frontier_subset_closure (by rw [hJ.frontier_inside]; exact hEp)
    · rw [← hE, ← Eh.preimage_closure, hE]
      exact frontier_subset_closure (by rw [hJ.frontier_outside]; exact hEp)

theorem getLast_of {l : List ℂ} {y : ℂ} (h : l.getLast? = some y) (hl : l ≠ []) :
    l.getLast hl = y := by
  rw [List.getLast?_eq_some_getLast hl] at h; exact Option.some.inj h

theorem jordan_sep {l P : List ℂ} {x y : ℂ} (hl : CArc (cpoly l) x y) (hP : CArc (cpoly P) x y)
    (hll : l.getLast? = some y) (hPl : P.getLast? = some y)
    (hmeet : ∀ q ∈ cpoly l, q ∈ cpoly P → q = x ∨ q = y) :
    Schoenflies.IsSeparating ((E : ℂ → Schoenflies.Plane) '' (cpoly l ∪ cpoly P)) := by
  have hl0 : l ≠ [] := by rintro rfl; simp at hll
  have hP0 : P ≠ [] := by rintro rfl; simp at hPl
  apply Schoenflies.isSeparating_of_isJordanCurveX
  · rw [image_union]
    refine Schoenflies.IsJordanCurve.two_arcs_of_two_arcs (carc_isArcBetween hl)
      (carc_isArcBetween hP) ?_
    rw [← image_inter E.injective]
    have : cpoly l ∩ cpoly P = {x, y} := by
      ext q; constructor
      · rintro ⟨h1, h2⟩; rcases hmeet q h1 h2 with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨carc_left_mem hl, carc_left_mem hP⟩
        · exact ⟨carc_right_mem hl, carc_right_mem hP⟩
    rw [this, image_pair]
  · refine ⟨l.map E ++ (P.map E).reverse, ?_⟩
    have h1 : l.map E ≠ [] := by simpa using hl0
    have h2 : (P.map E).reverse ≠ [] := by simpa using hP0
    rw [Schoenflies.poly_append_of_eqX h1 h2, Schoenflies.poly_reverse, image_union, cpoly_image,
      cpoly_image]
    rw [List.head_reverse, List.getLast_map, List.getLast_map, getLast_of hll, getLast_of hPl]

theorem eq_mul_of_arg {c a : ℂ} (hc : c ≠ 0) (ha : a ≠ 0) (h : arg c = arg a) :
    c = ((‖c‖ / ‖a‖ : ℝ) : ℂ) * a := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 := Complex.norm_mul_exp_arg_mul_I c
  have h2 := Complex.norm_mul_exp_arg_mul_I a
  have hnb' : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hna.ne'
  calc c = (‖c‖ : ℂ) * cexp (↑(arg c) * I) := h1.symm
    _ = ((‖c‖ / ‖a‖ : ℝ) : ℂ) * ((‖a‖ : ℂ) * cexp (↑(arg a) * I)) := by
      rw [h]; push_cast; field_simp
    _ = _ := by rw [h2]

theorem arg_eq_of_ccw_eq {a b c : ℂ} (h : ccw a c = ccw a b) : arg c = arg b := by
  have h1 := ccw_angle a c
  have h2 := ccw_angle a b
  rw [h, h2] at h1
  have : ((arg c : ℝ) : Real.Angle) = arg b := by
    have := congrArg (· + ((arg a : ℝ) : Real.Angle)) h1
    simpa [Real.Angle.coe_sub] using this.symm
  exact (arg_coe_angle_eq_iff).1 this

theorem ray_mem_of_arg {J : Set ℂ} {x a c : ℂ} {ρ : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    (h : arg c = arg a) (hcρ : ‖c‖ < ρ)
    (hray : ∀ s : ℝ, 0 < s → s * ‖a‖ < ρ → x + (s : ℂ) * a ∈ J) : x + c ∈ J := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  rw [eq_mul_of_arg hc ha h]
  refine hray _ (div_pos (norm_pos_iff.2 hc) hna) ?_
  rwa [div_mul_cancel₀ _ hna.ne']

theorem ball_compl {J : Set ℂ} {x α β : ℂ} {ρ : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hαβ : arg α ≠ arg β) (hxJ : x ∈ J)
    (hα : ∀ s : ℝ, 0 < s → s * ‖α‖ < ρ → x + (s : ℂ) * α ∈ J)
    (hβ : ∀ s : ℝ, 0 < s → s * ‖β‖ < ρ → x + (s : ℂ) * β ∈ J)
    {q : ℂ} (hq : ‖q - x‖ < ρ) (hqJ : q ∉ J) :
    q ∈ Sec x α (ccw α β) ρ ∪ Sec x β (ccw β α) ρ := by
  set c := q - x with hcdef
  have hq' : q = x + c := by rw [hcdef]; ring
  have hc : c ≠ 0 := by intro h; rw [hq', h, add_zero] at hqJ; exact hqJ hxJ
  have hnα : arg c ≠ arg α := fun h => hqJ (hq' ▸ ray_mem_of_arg hc hα0 h hq hα)
  have hnβ : arg c ≠ arg β := fun h => hqJ (hq' ▸ ray_mem_of_arg hc hβ0 h hq hβ)
  have h2pi : ccw α c < 2 * π :=
    lt_of_le_of_ne (ccw_le _ _) fun h => hnα (ccw_eq_two_pi_iff.1 h).symm
  have hne : ccw α c ≠ ccw α β := fun h => hnβ (arg_eq_of_ccw_eq h)
  rw [hq']
  rcases lt_or_gt_of_ne hne with h | h
  · left; rw [mem_Sec_iff hc (ccw_le _ _)]; exact ⟨h, hq⟩
  · right
    rw [mem_Sec_iff hc (ccw_le _ _)]
    refine ⟨?_, hq⟩
    rw [ccw_sub h]
    have := ccw_add_swap hαβ
    linarith

theorem secs_split {J In Out : Set ℂ} {x α β : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hα0 : α ≠ 0)
    (hβ0 : β ≠ 0) (hαβ : arg α ≠ arg β) (hxJ : x ∈ J) (hL : LocalAt J x {α, β} ρ)
    (hα : ∀ s : ℝ, 0 < s → s * ‖α‖ < ρ → x + (s : ℂ) * α ∈ J)
    (hβ : ∀ s : ℝ, 0 < s → s * ‖β‖ < ρ → x + (s : ℂ) * β ∈ J)
    (hIn : IsOpen In) (hOut : IsOpen Out) (hdis : Disjoint In Out) (hU : In ∪ Out = Jᶜ)
    (hcI : x ∈ closure In) (hcO : x ∈ closure Out) :
    (Sec x α (ccw α β) ρ ⊆ In ∧ Sec x β (ccw β α) ρ ⊆ Out) ∨
      (Sec x α (ccw α β) ρ ⊆ Out ∧ Sec x β (ccw β α) ρ ⊆ In) := by
  have hD1 : Disjoint (Sec x α (ccw α β) ρ) J := by
    refine Sec_disjoint hL (ccw_le _ _) ?_
    rintro c (rfl | rfl)
    · exact ⟨hα0, by rw [ccw_self]; exact ccw_le _ _⟩
    · exact ⟨hβ0, le_rfl⟩
  have hD2 : Disjoint (Sec x β (ccw β α) ρ) J := by
    refine Sec_disjoint hL (ccw_le _ _) ?_
    rintro c (rfl | rfl)
    · exact ⟨hα0, le_rfl⟩
    · exact ⟨hβ0, by rw [ccw_self]; exact ccw_le _ _⟩
  have hs1 : Sec x α (ccw α β) ρ ⊆ In ∪ Out := hU ▸ fun z hz hzJ => disjoint_left.1 hD1 hz hzJ
  have hs2 : Sec x β (ccw β α) ρ ⊆ In ∪ Out := hU ▸ fun z hz hzJ => disjoint_left.1 hD2 hz hzJ
  have bad : ∀ {A B : Set ℂ}, IsOpen B → Disjoint A B → B ⊆ Jᶜ → x ∈ closure B →
      Sec x α (ccw α β) ρ ⊆ A → Sec x β (ccw β α) ρ ⊆ A → False := by
    intro A B hB hAB hBJ hcB h1 h2
    obtain ⟨q, hqB, hq⟩ := Metric.mem_closure_iff.1 hcB ρ hρ
    rw [dist_comm, dist_eq_norm] at hq
    rcases ball_compl hα0 hβ0 hαβ hxJ hα hβ hq (hBJ hqB) with h | h
    · exact disjoint_left.1 hAB (h1 h) hqB
    · exact disjoint_left.1 hAB (h2 h) hqB
  have hOJ : Out ⊆ Jᶜ := hU ▸ subset_union_right
  have hIJ : In ⊆ Jᶜ := hU ▸ subset_union_left
  rcases (isConnected_Sec x α (ccw_pos α β) hρ).isPreconnected.subset_or_subset hIn hOut hdis
    hs1 with h1 | h1 <;>
  rcases (isConnected_Sec x β (ccw_pos β α) hρ).isPreconnected.subset_or_subset hIn hOut hdis
    hs2 with h2 | h2
  · exact (bad hOut hdis hOJ hcO h1 h2).elim
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact (bad hIn hdis.symm hIJ hcI h1 h2).elim

theorem side {J In Out S T : Set ℂ} (hIn : IsOpen In) (hOut : IsOpen Out) (hdis : Disjoint In Out)
    (hU : In ∪ Out = Jᶜ) (hS : IsPreconnected S) (hSJ : Disjoint S J) (hT : T ⊆ In)
    (hST : (S ∩ T).Nonempty) : S ⊆ In := by
  have hsub : S ⊆ In ∪ Out := hU ▸ fun z hz hzJ => disjoint_left.1 hSJ hz hzJ
  rcases hS.subset_or_subset hIn hOut hdis hsub with h | h
  · exact h
  · obtain ⟨q, hqS, hqT⟩ := hST
    exact (disjoint_left.1 hdis (hT hqT) (h hqS)).elim

theorem same_region {J In Out A : Set ℂ} (hIn : IsOpen In) (hOut : IsOpen Out)
    (hdis : Disjoint In Out) (hU : In ∪ Out = Jᶜ) (hA : IsPreconnected A) (hAJ : Disjoint A J)
    {p q : ℂ} (hp : p ∈ A) (hq : q ∈ A) (hpI : p ∈ In) (hqO : q ∈ Out) : False := by
  have hsub : A ⊆ In ∪ Out := hU ▸ fun z hz hzJ => disjoint_left.1 hAJ hz hzJ
  rcases hA.subset_or_subset hIn hOut hdis hsub with h | h
  · exact disjoint_left.1 hdis (h hq) hqO
  · exact disjoint_left.1 hdis hpI (h hp)

theorem seg_param {x z α q : ℂ} {r : ℝ} (hz : z = x + (r : ℂ) * α) (hq : q ∈ segment ℝ x z) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ q = x + ((b * r : ℝ) : ℂ) * α := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  refine ⟨b, hb, by linarith, ?_⟩
  obtain rfl : a = 1 - b := by linarith
  rw [hz]
  simp only [Complex.real_smul]
  push_cast; ring

theorem ray_in_arc {l : List ℂ} {x y z α : ℂ} {r δ ρ : ℝ} (hl : CArc (cpoly l) x y)
    (hz : z = x + (r : ℂ) * α) (hr : 0 < r) (hα1 : ‖α‖ = 1)
    (hnear : ∀ q ∈ cpoly l, ‖q - x‖ < δ → q ∈ segment ℝ x z) (hρδ : ρ ≤ δ)
    (hρy : ρ ≤ ‖y - x‖) :
    ∀ s : ℝ, 0 < s → s * ‖α‖ < ρ → x + (s : ℂ) * α ∈ cpoly l := by
  intro s hs hsρ
  rw [hα1, mul_one] at hsρ
  have hiv := (carc_preconnected hl).intermediate_value (carc_left_mem hl) (carc_right_mem hl)
    (f := fun q => ‖q - x‖) (by fun_prop)
  obtain ⟨q, hq, hqs⟩ := hiv ⟨by simp only [sub_self, norm_zero]; linarith, by linarith⟩
  simp only at hqs
  obtain ⟨b, hb0, -, rfl⟩ := seg_param hz (hnear q hq (by linarith))
  have : b * r = s := by
    rw [add_sub_cancel_left, norm_mul, hα1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hqs
    exact hqs
  rw [this] at hq; exact hq

end CrossAux

namespace PDraw

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} (D : PDraw H)

open CrossAux

theorem sym2_ne_of {a b c d : V} (h1 : b ≠ d) (h2 : a ≠ d ∨ b ≠ c) : s(a, b) ≠ s(c, d) := by
  intro h
  rcases Sym2.eq_iff.1 h with ⟨-, h'⟩ | ⟨h', h''⟩
  · exact h1 h'
  · rcases h2 with h2 | h2
    · exact h2 h'
    · exact h2 h''

theorem localJ {w1 w3 : V} (h13 : H.Adj w1 w3) {l : List ℂ} {z α : ℂ} {r δ R ρ : ℝ}
    (hz : z = D.pos w1 + (r : ℂ) * α) (hr : 0 < r)
    (hnear : ∀ q ∈ cpoly l, ‖q - D.pos w1‖ < δ → q ∈ segment ℝ (D.pos w1) z)
    (hLoc : LocalAt D.K (D.pos w1) (Set.range fun v : H.neighborSet w1 => D.dir w1 v) R)
    (hRlt : ∀ v : H.neighborSet w1, R < ‖D.dir w1 v‖) (hρδ : ρ ≤ δ) (hρR : ρ ≤ R) :
    LocalAt (cpoly l ∪ cpoly (D.path w1 w3)) (D.pos w1) {α, D.dir w1 w3} ρ := by
  intro q hqJ hqρ
  rcases hqJ with hq | hq
  · obtain ⟨b, hb0, -, rfl⟩ := seg_param hz (hnear q hq (by linarith))
    rcases hb0.lt_or_eq with hb | hb
    · exact Or.inr ⟨α, by simp, b * r, by positivity, rfl⟩
    · left; rw [← hb]; simp
  · rcases hLoc q (D.mem_K_of_mem_cpoly h13 hq) (by linarith) with h | ⟨c, ⟨v, rfl⟩, s, hs, hqs⟩
    · exact Or.inl h
    · by_cases hv : (v : V) = w3
      · subst hv; exact Or.inr ⟨_, by simp, s, hs, hqs⟩
      · left
        have hnorm : ‖q - D.pos w1‖ = s * ‖D.dir w1 v‖ := by
          rw [hqs, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
        have hs1 : s ≤ 1 := by
          by_contra hcon; push Not at hcon
          have := hRlt v
          nlinarith [norm_nonneg (D.dir w1 v)]
        have hqv : q ∈ cpoly (D.path w1 v) := hqs ▸ D.init_seg_mem v.2 hs.le hs1
        obtain ⟨w, hw, hw1, hw2⟩ := D.arc_inter w1 v w1 w3 v.2 h13
          (sym2_ne_of hv (Or.inl h13.ne)) q hqv hq
        rcases hw1 with rfl | rfl
        · exact hw
        · rcases hw2 with h | h
          · rw [hw, h]
          · exact absurd h hv

theorem tail_disj {w1 w3 v : V} (h1v : H.Adj w1 v) (h13 : H.Adj w1 w3) (hv3 : v ≠ w3)
    {l : List ℂ} (hlK : ∀ q ∈ cpoly l, q ∈ D.K → q = D.pos w1 ∨ q = D.pos w3) :
    Disjoint (cpoly (D.path w1 v) \ {D.pos w1}) (cpoly l ∪ cpoly (D.path w1 w3)) := by
  rw [disjoint_left]
  rintro q ⟨hq, hqne⟩ (hql | hq3)
  · rcases hlK q hql (D.mem_K_of_mem_cpoly h1v hq) with h | h
    · exact hqne h
    · rcases D.arc_vert w1 v w3 h1v (h ▸ hq) with h' | h'
      · exact h13.ne h'.symm
      · exact hv3 h'.symm
  · obtain ⟨w, hw, hw1, hw2⟩ := D.arc_inter w1 v w1 w3 h1v h13
      (sym2_ne_of hv3 (Or.inl h13.ne)) q hq hq3
    rcases hw1 with rfl | rfl
    · exact hqne hw
    · rcases hw2 with h | h
      · exact h1v.ne h.symm
      · exact hv3 h

theorem opp_disj {w0 w1 w2 w3 : V} (h02 : H.Adj w0 w2) (h13 : H.Adj w1 w3) (h01 : w0 ≠ w1)
    (h03 : w0 ≠ w3) (h12 : w1 ≠ w2) (h23 : w2 ≠ w3) {l : List ℂ}
    (hlK : ∀ q ∈ cpoly l, q ∈ D.K → q = D.pos w1 ∨ q = D.pos w3) :
    Disjoint (cpoly (D.path w0 w2)) (cpoly l ∪ cpoly (D.path w1 w3)) := by
  rw [disjoint_left]
  rintro q hq (hql | hq3)
  · rcases hlK q hql (D.mem_K_of_mem_cpoly h02 hq) with h | h
    · rcases D.arc_vert w0 w2 w1 h02 (h ▸ hq) with h' | h'
      · exact h01 h'.symm
      · exact h12 h'
    · rcases D.arc_vert w0 w2 w3 h02 (h ▸ hq) with h' | h'
      · exact h03 h'.symm
      · exact h23 h'.symm
  · obtain ⟨w, -, hw1, hw2⟩ := D.arc_inter w0 w2 w1 w3 h02 h13
      (sym2_ne_of h23 (Or.inl h03)) q hq hq3
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · exact h01 h
    · exact h03 h
    · exact h12 h.symm
    · exact h23 h

/-- The sector at a vertex between the radial ray and another ray contains the start of an edge. -/
theorem start_in_sec {u v : V} (huv : H.Adj u v) {a γ ρ R : ℝ} {α : ℂ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hR : R < ‖D.dir u v‖) (hang : ccw α (D.dir u v) < γ)
    (hγ : γ ≤ 2 * π) (ha : a = ρ / (2 * ‖D.dir u v‖)) :
    D.pos u + (a : ℂ) * D.dir u v ∈ Sec (D.pos u) α γ ρ ∩ (cpoly (D.path u v) \ {D.pos u}) := by
  have hd := D.dir_ne_zero huv
  have hnd : 0 < ‖D.dir u v‖ := norm_pos_iff.2 hd
  have ha0 : 0 < a := by rw [ha]; positivity
  have hnorm : ‖(a : ℂ) * D.dir u v‖ = ρ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le, ha]; field_simp
  have hne : (a : ℂ) * D.dir u v ≠ 0 := mul_ne_zero (by exact_mod_cast ha0.ne') hd
  refine ⟨?_, D.init_seg_mem huv ha0.le ?_, ?_⟩
  · rw [mem_Sec_iff hne hγ, ccw_smul_right _ _ ha0, hnorm]; exact ⟨hang, by linarith⟩
  · rw [ha, div_le_one (by positivity)]; linarith
  · intro h
    have : (a : ℂ) * D.dir u v = 0 := by simpa using h
    exact hne this

theorem crossing (d : H.Dart)
    (hdist : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → (D.phi^[i] d).fst ≠ (D.phi^[j] d).fst)
    (h02 : H.Adj (D.phi^[0] d).fst (D.phi^[2] d).fst)
    (h13 : H.Adj (D.phi^[1] d).fst (D.phi^[3] d).fst) : False := by
  have h01 : d.fst ≠ (D.phi d).fst := hdist 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h03 : d.fst ≠ (D.phi (D.phi (D.phi d))).fst := hdist 0 3 (by norm_num) (by norm_num) (by norm_num)
  have h12 : (D.phi d).fst ≠ (D.phi (D.phi d)).fst := hdist 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h23 : (D.phi (D.phi d)).fst ≠ (D.phi (D.phi (D.phi d))).fst :=
    hdist 2 3 (by norm_num) (by norm_num) (by norm_num)
  have h02' : H.Adj d.fst (D.phi (D.phi d)).fst := h02
  have h13' : H.Adj (D.phi d).fst (D.phi (D.phi (D.phi d))).fst := h13
  set d1 := D.phi d with hd1
  set d2 := D.phi d1 with hd2
  set d3 := D.phi d2 with hd3
  set w0 := d.fst
  set w1 := d1.fst
  set w2 := d2.fst
  set w3 := d3.fst
  have h10 : H.Adj w1 w0 := d.adj.symm
  have h12a : H.Adj w1 w2 := d1.adj
  have hsig : (D.σ d1.fst ⟨d1.snd, (H.mem_neighborSet _ _).2 d1.adj⟩ : V) = w0 := by
    show (D.σ d.snd ((D.σ d.snd).symm ⟨d.fst, _⟩) : V) = d.fst
    rw [Equiv.apply_symm_apply]
  have hg : D.gap d1 = ccw (D.dir w1 w2) (D.dir w1 w0) := by
    unfold gap; rw [hsig]; rfl
  have hn : ((D.dirs w1).next ⟨w2, h12a⟩ : V) = w0 := hsig
  have hB : ccw (D.dir w1 w2) (D.dir w1 w0) < ccw (D.dir w1 w2) (D.dir w1 w3) := by
    have hb := (D.dirs w1).between ⟨w2, h12a⟩ ⟨w3, h13'⟩
      (fun h => h03 ((congrArg Subtype.val h).trans hn).symm)
    change ccw (D.dir w1 w2) (D.dir w1 ((D.dirs w1).next ⟨w2, h12a⟩ : V)) <
      ccw (D.dir w1 w2) (D.dir w1 w3) at hb
    rwa [hn] at hb
  have hB2 : ccw (D.dir w1 w2) (D.dir w1 w3) < 2 * π :=
    (D.dirs w1).ccw_lt_of_ne (i := ⟨w2, h12a⟩) (k := ⟨w3, h13'⟩)
      (fun h => h23 (congrArg Subtype.val h))
  have h2β : arg (D.dir w1 w2) ≠ arg (D.dir w1 w3) := fun h => h23 (D.arg_dir_inj h12a h13' h)
  -- corners and the face arc
  obtain ⟨z, hz⟩ := D.exists_cornerPt d1
  obtain ⟨y2, hy2⟩ := D.exists_cornerPt d2
  obtain ⟨zw, hzw⟩ := D.exists_cornerPt d3
  have hsf := (D.face_step d1 hz hy2).trans (D.face_step d2 hy2 hzw)
  have hP : D.pos w1 ≠ D.pos w3 := fun h => h13'.ne (D.pos_inj h)
  obtain ⟨l, -, hll, hl, hlK, ⟨δ, hδ, hnear⟩, -⟩ := face_arc D.isClosed_K (D.pos_mem_K w1)
    (D.pos_mem_K w3) (D.cornerPt_sees hz) (D.cornerPt_sees hzw) hsf hP
  obtain ⟨r, θ, hr, hθ, hθg, hzeq, -⟩ := hz
  rw [hg] at hθg
  set a2 := D.dir w1 w2
  set a0 := D.dir w1 w0
  set β := D.dir w1 w3
  set α := ray a2 θ with hαdef
  have hzeq' : z = D.pos w1 + (r : ℂ) * α := hzeq
  have hα1 : ‖α‖ = 1 := norm_ray _ _
  -- angles
  have hθ2 : ccw a2 α = θ := ccw_eq_of_angle ⟨hθ, by linarith [ccw_le a2 a0]⟩
    (by rw [Real.Angle.coe_sub, hαdef, arg_ray_angle, Real.Angle.coe_add]; abel)
  have hαβ : arg α ≠ arg β := by
    intro h
    have : ccw a2 α = ccw a2 β := by unfold ccw; rw [h]
    linarith
  have hαa0 : ccw α a0 = ccw a2 a0 - θ := by rw [ccw_sub (by rw [hθ2]; exact hθg), hθ2]
  have hαβ' : ccw α β = ccw a2 β - θ := by rw [ccw_sub (by rw [hθ2]; linarith), hθ2]
  have hβa2 : ccw β a2 = 2 * π - ccw a2 β := by have := ccw_add_swap h2β; linarith
  have hβα : ccw β α = ccw β a2 + θ := by
    rw [ccw_add β a2 α (by rw [hβa2, hθ2]; linarith), hθ2]
  -- the Jordan curve and its regions
  have hsep := jordan_sep hl (D.arc w1 w3 h13') hll (D.path_last w1 w3 h13')
    (fun q hq hq' => hlK q hq (D.mem_K_of_mem_cpoly h13' hq'))
  obtain ⟨In, Out, hIn, hOut, hdis, hU, hcl⟩ := regions hsep
  obtain ⟨R, hR, hLoc, hRlt⟩ := D.local_at w1
  set ρ := min (min δ R) (min r ‖D.pos w3 - D.pos w1‖) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hδ hR) (lt_min hr (norm_pos_iff.2 (sub_ne_zero.2 hP.symm)))
  have hρδ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρR : ρ ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  have hρy : ρ ≤ ‖D.pos w3 - D.pos w1‖ := (min_le_right _ _).trans (min_le_right _ _)
  have hL := D.localJ h13' hzeq' hr hnear hLoc hRlt hρδ hρR
  have hαray : ∀ s : ℝ, 0 < s → s * ‖α‖ < ρ →
      D.pos w1 + (s : ℂ) * α ∈ cpoly l ∪ cpoly (D.path w1 w3) := fun s hs h =>
    Or.inl (ray_in_arc hl hzeq' hr hα1 hnear hρδ hρy s hs h)
  have hβray : ∀ s : ℝ, 0 < s → s * ‖β‖ < ρ →
      D.pos w1 + (s : ℂ) * β ∈ cpoly l ∪ cpoly (D.path w1 w3) := by
    intro s hs h
    have hb := hRlt ⟨w3, h13'⟩
    have hnb : 0 < ‖β‖ := by linarith
    refine Or.inr (D.init_seg_mem h13' hs.le ?_)
    exact le_of_lt ((mul_lt_iff_lt_one_left hnb).1 (by change s * ‖β‖ < ‖β‖; linarith))
  have hxJ : D.pos w1 ∈ cpoly l ∪ cpoly (D.path w1 w3) := Or.inl (carc_left_mem hl)
  have hsplit := secs_split hρ (ray_ne_zero _ _) (D.dir_ne_zero h13') hαβ hxJ hL hαray hβray
    hIn hOut hdis hU (hcl _ hxJ).1 (hcl _ hxJ).2
  -- starts of the edges to `w0` and `w2`
  have hp0 := D.start_in_sec h10 hρ hρR (hRlt ⟨w0, h10⟩)
    (show ccw α a0 < ccw α β by rw [hαa0, hαβ']; linarith) (ccw_le _ _) rfl
  have hp2 := D.start_in_sec h12a hρ hρR (hRlt ⟨w2, h12a⟩)
    (show ccw β a2 < ccw β α by rw [hβα]; linarith) (ccw_le _ _) rfl
  have hT0 := carc_tail (D.arc w1 w0 h10)
  have hT2 := carc_tail (D.arc w1 w2 h12a)
  have hD0 := D.tail_disj h10 h13' h03 hlK
  have hD2 := D.tail_disj h12a h13' h23 hlK
  have hw0 : D.pos w0 ∈ cpoly (D.path w1 w0) \ {D.pos w1} :=
    ⟨carc_right_mem (D.arc w1 w0 h10), fun h => h01 (D.pos_inj h)⟩
  have hw2 : D.pos w2 ∈ cpoly (D.path w1 w2) \ {D.pos w1} :=
    ⟨carc_right_mem (D.arc w1 w2 h12a), fun h => h12 (D.pos_inj h).symm⟩
  have hA := carc_preconnected (D.arc w0 w2 h02')
  have hAD := D.opp_disj h02' h13' h01 h03 h12 h23 hlK
  have hA0 := carc_left_mem (D.arc w0 w2 h02')
  have hA2 := carc_right_mem (D.arc w0 w2 h02')
  have hU' : Out ∪ In = (cpoly l ∪ cpoly (D.path w1 w3))ᶜ := by rw [union_comm]; exact hU
  rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have s0 := side hIn hOut hdis hU hT0 hD0 h1 ⟨_, hp0.2, hp0.1⟩
    have s2 := side hOut hIn hdis.symm hU' hT2 hD2 h2 ⟨_, hp2.2, hp2.1⟩
    exact same_region hIn hOut hdis hU hA hAD hA0 hA2 (s0 hw0) (s2 hw2)
  · have s0 := side hOut hIn hdis.symm hU' hT0 hD0 h1 ⟨_, hp0.2, hp0.1⟩
    have s2 := side hIn hOut hdis hU hT2 hD2 h2 ⟨_, hp2.2, hp2.1⟩
    exact same_region hIn hOut hdis hU hA hAD hA2 hA0 (s2 hw2) (s0 hw0)

end PDraw

end WSPlanar
end

-- ===== from Solutions/PL/Conn.lean =====
section
/-! # A maximal drawing is connected -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Complex Set Real Classical

namespace WSPlanar


namespace PDraw

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} (D : PDraw H)

/-- The part of the drawing carried by a set of vertices. -/
def KS (S : Set V) : Set ℂ :=
  (⋃ u ∈ S, ⋃ v, ⋃ (_ : H.Adj u v), cpoly (D.path u v)) ∪ D.pos '' S

theorem mem_KS {S : Set V} {u : V} {p : ℂ} (hu : u ∈ S)
    (hp : p = D.pos u ∨ ∃ v, H.Adj u v ∧ p ∈ cpoly (D.path u v)) : p ∈ D.KS S := by
  rcases hp with rfl | ⟨v, h, hp⟩
  · exact Or.inr ⟨u, hu, rfl⟩
  · exact Or.inl (mem_biUnion hu (mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨h, hp⟩⟩))

theorem KS_cases {S : Set V} {p : ℂ} (hp : p ∈ D.KS S) :
    ∃ u ∈ S, p = D.pos u ∨ ∃ v, H.Adj u v ∧ p ∈ cpoly (D.path u v) := by
  rcases hp with hp | ⟨u, hu, rfl⟩
  · simp only [mem_iUnion] at hp
    obtain ⟨u, hu, v, h, hp⟩ := hp
    exact ⟨u, hu, Or.inr ⟨v, h, hp⟩⟩
  · exact ⟨u, hu, Or.inl rfl⟩

theorem isCompact_KS (S : Set V) : IsCompact (D.KS S) := by
  refine IsCompact.union ?_ ((Set.toFinite S).image _).isCompact
  exact (Set.toFinite S).isCompact_biUnion fun u _ =>
    isCompact_iUnion fun v => isCompact_iUnion fun _ => isCompact_cpoly _

theorem KS_sub_K (S : Set V) : D.KS S ⊆ D.K := by
  intro z hz
  obtain ⟨u, -, h | ⟨v, h, hz⟩⟩ := D.KS_cases hz
  · rw [h]; exact D.pos_mem_K u
  · exact D.mem_K_of_mem_cpoly h hz

theorem K_sub (S : Set V) : D.K ⊆ D.KS S ∪ D.KS Sᶜ := by
  intro z hz
  have key : ∀ u, (z = D.pos u ∨ ∃ v, H.Adj u v ∧ z ∈ cpoly (D.path u v)) →
      z ∈ D.KS S ∪ D.KS Sᶜ := by
    intro u hzu
    by_cases hu : u ∈ S
    · exact Or.inl (D.mem_KS hu hzu)
    · exact Or.inr (D.mem_KS (show u ∈ Sᶜ from hu) hzu)
  rcases hz with hz | ⟨u, rfl⟩
  · simp only [mem_iUnion] at hz
    obtain ⟨u, v, h, hz⟩ := hz
    exact key u (Or.inr ⟨v, h, hz⟩)
  · exact key u (Or.inl rfl)

theorem KS_disj {S : Set V} (hS : ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S)) {z : ℂ}
    (h1 : z ∈ D.KS S) (h2 : z ∈ D.KS Sᶜ) : False := by
  obtain ⟨u1, hu1, h1⟩ := D.KS_cases h1
  obtain ⟨u2, hu2, h2⟩ := D.KS_cases h2
  have hu2' : u2 ∉ S := hu2
  rcases h1 with rfl | ⟨v1, a1, z1⟩ <;> rcases h2 with h2 | ⟨v2, a2, z2⟩
  · exact hu2' (D.pos_inj h2 ▸ hu1)
  · rcases D.arc_vert u2 v2 u1 a2 z2 with rfl | rfl
    · exact hu2' hu1
    · exact hu2' ((hS _ _ a2).2 hu1)
  · subst h2
    rcases D.arc_vert u1 v1 u2 a1 z1 with rfl | rfl
    · exact hu2' hu1
    · exact hu2' ((hS _ _ a1).1 hu1)
  · by_cases he : s(u1, v1) = s(u2, v2)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact hu2' hu1
      · exact hu2' ((hS _ _ a1).1 hu1)
    · obtain ⟨w, -, hw1, hw2⟩ := D.arc_inter u1 v1 u2 v2 a1 a2 he z z1 z2
      have hwS : w ∈ S := by
        rcases hw1 with rfl | rfl
        · exact hu1
        · exact (hS _ _ a1).1 hu1
      rcases hw2 with rfl | rfl
      · exact hu2' hwS
      · exact hu2' ((hS _ _ a2).2 hwS)

/-- If no non-edge can be drawn as an arc meeting the drawing only at its ends, the graph is
connected. -/
theorem connected_of_max [Nonempty V]
    (hmax : ∀ x y : V, x ≠ y → ¬ H.Adj x y → ∀ A : Set ℂ, CArc A (D.pos x) (D.pos y) →
      (∀ q ∈ A, q ∈ D.K → q = D.pos x ∨ q = D.pos y) → False) :
    H.Connected := by
  by_contra hnc
  have hnp : ¬ H.Preconnected := fun hp => hnc ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnp
  push Not at hnp
  obtain ⟨a, b, hab⟩ := hnp
  let C : Set V := {v | H.Reachable a v}
  have hS : ∀ x y, H.Adj x y → (x ∈ C ↔ y ∈ C) := fun x y hxy =>
    ⟨fun h => SimpleGraph.Reachable.trans h hxy.reachable,
      fun h => SimpleGraph.Reachable.trans h hxy.symm.reachable⟩
  have haC : a ∈ C := SimpleGraph.Reachable.refl a
  have hbC : b ∈ Cᶜ := hab
  have hne1 : (D.KS C).Nonempty := ⟨_, D.mem_KS haC (Or.inl rfl)⟩
  have hne2 : (D.KS Cᶜ).Nonempty := ⟨_, D.mem_KS hbC (Or.inl rfl)⟩
  obtain ⟨⟨p, q⟩, ⟨hp1, hq2⟩, hmin⟩ := ((D.isCompact_KS C).prod (D.isCompact_KS Cᶜ)).exists_isMinOn
    (hne1.prod hne2) (continuous_dist.continuousOn)
  have hpq : p ≠ q := by
    rintro rfl; exact D.KS_disj hS hp1 hq2
  have hnpq : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  have hseg : ∀ s : ℝ, 0 < s → s < 1 → p + (s : ℂ) * (q - p) ∉ D.K := by
    intro s hs0 hs1 hw
    rcases D.K_sub C hw with h | h
    · have := isMinOn_iff.1 hmin (_, q) (mk_mem_prod h hq2)
      simp only [dist_eq_norm] at this
      have he : p + (s : ℂ) * (q - p) - q = ((1 - s : ℝ) : ℂ) * (p - q) := by push_cast; ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
      nlinarith
    · have := isMinOn_iff.1 hmin (p, _) (mk_mem_prod hp1 h)
      simp only [dist_eq_norm] at this
      have he : p - (p + (s : ℂ) * (q - p)) = ((s : ℝ) : ℂ) * (p - q) := by ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le] at this
      nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℂ, m = p + (1 / 2 : ℂ) * (q - p) := ⟨_, rfl⟩
  have hsp : Sees D.K p m := by
    refine ⟨fun h => hpq (by linear_combination 2 * hm - 2 * h), fun t ht0 ht1 => ?_⟩
    have : p + (t : ℂ) * (m - p) = p + ((t / 2 : ℝ) : ℂ) * (q - p) := by
      rw [hm]; push_cast; ring
    rw [this]; exact hseg _ (by linarith) (by linarith)
  have hsq : Sees D.K q m := by
    refine ⟨fun h => hpq (by linear_combination 2 * h - 2 * hm), fun t ht0 ht1 => ?_⟩
    have : q + (t : ℂ) * (m - q) = p + ((1 - t / 2 : ℝ) : ℂ) * (q - p) := by
      rw [hm]; push_cast; ring
    rw [this]; exact hseg _ (by linarith) (by linarith)
  obtain ⟨u, hu, c, hc, hmc⟩ := D.seen_point (D.KS_sub_K C hp1) hsp
  obtain ⟨y, hy, c', hc', hmc'⟩ := D.seen_point (D.KS_sub_K Cᶜ hq2) hsq
  have huC : u ∈ C := by
    by_contra h
    exact D.KS_disj hS hp1 (D.mem_KS (show u ∈ Cᶜ from h) hu)
  have hyC : y ∉ C := by
    intro h
    exact D.KS_disj hS (D.mem_KS h hy) hq2
  have huy : u ≠ y := by rintro rfl; exact hyC huC
  obtain ⟨l, -, -, hl, hlK, -, -⟩ := face_arc D.isClosed_K (D.pos_mem_K u) (D.pos_mem_K y)
    hc hc' (hmc.symm.trans hmc') (fun h => huy (D.pos_inj h))
  exact hmax u y huy (fun h => hyC ((hS _ _ h).1 huC)) _ hl hlK

end PDraw

end WSPlanar
end

-- ===== from Solutions/PL/Trans.lean =====
section
/-! # Set-level plane drawings and their translation -/

set_option autoImplicit false

open Set Schoenflies unitInterval

namespace WSPlanar

def toP (q : ℝ × ℝ) : Plane := Plane.mk q.1 q.2
def ofP (z : Plane) : ℝ × ℝ := (z 0, z 1)

@[simp] theorem ofP_toP (q : ℝ × ℝ) : ofP (toP q) = q := by
  simp [ofP, toP]

@[simp] theorem toP_ofP (z : Plane) : toP (ofP z) = z := by
  ext i; fin_cases i <;> simp [ofP, toP]

theorem continuous_toP : Continuous toP := by
  unfold toP Plane.mk
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

theorem continuous_ofP : Continuous ofP := by
  unfold ofP
  exact (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

theorem toP_injective : Function.Injective toP := fun a b h => by
  rw [← ofP_toP a, ← ofP_toP b, h]

variable {V : Type} [Fintype V] [LinearOrder V]

/-- A set-level drawing: vertex points and, for each edge, an arc between its end points. -/
structure SDraw (H : SimpleGraph V) where
  pos : V → Plane
  pos_inj : Function.Injective pos
  arc : V → V → Set Plane
  arc_symm : ∀ u v, arc u v = arc v u
  isArc : ∀ u v, H.Adj u v → IsArcBetween (arc u v) (pos u) (pos v)
  vert : ∀ u v w, H.Adj u v → pos w ∈ arc u v → w = u ∨ w = v
  inter : ∀ u v x y, H.Adj u v → H.Adj x y → s(u, v) ≠ s(x, y) → ∀ z ∈ arc u v, z ∈ arc x y →
    ∃ w, z = pos w ∧ (w = u ∨ w = v) ∧ (w = x ∨ w = y)

theorem sdraw_of_drawing {H : SimpleGraph V} (h : WilliamsonShmoys.HasPlanarDrawingOn H) :
    Nonempty (SDraw H) := by
  classical
  obtain ⟨p, arc, hp, harc, hcross⟩ := h
  let A : V → V → Set Plane := fun u v =>
    if u < v then toP '' (arc u v '' I) else toP '' (arc v u '' I)
  have hA : ∀ u v, u < v → A u v = toP '' (arc u v '' I) := fun u v h => if_pos h
  have hA' : ∀ u v, v < u → A u v = toP '' (arc v u '' I) := fun u v h => if_neg (not_lt.2 h.le)
  have hsymm : ∀ u v, A u v = A v u := by
    intro u v
    rcases lt_trichotomy u v with h | rfl | h
    · rw [hA u v h, hA' v u h]
    · rfl
    · rw [hA' u v h, hA v u h]
  -- the basic arc fact for u < v
  have base : ∀ u v, u < v → H.Adj u v → IsArcBetween (A u v) (toP (p u)) (toP (p v)) := by
    intro u v huv hadj
    obtain ⟨hc, hi, h0, h1, -⟩ := harc u v huv hadj
    refine ⟨toP ∘ arc u v, continuous_toP.comp_continuousOn hc, ?_, ?_, ?_, ?_⟩
    · exact toP_injective.injOn.comp hi (mapsTo_image _ _)
    · rw [hA u v huv, image_comp]
    · simp [h0]
    · simp [h1]
  -- interior points are not vertices
  have interior : ∀ u v, u < v → H.Adj u v → ∀ t ∈ I, ∀ w, arc u v t = p w → t = 0 ∨ t = 1 := by
    intro u v huv hadj t ht w hw
    obtain ⟨-, -, -, -, hint⟩ := harc u v huv hadj
    by_contra hne
    push Not at hne
    exact hint t ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩ w hw
  -- a vertex on the arc of uv is u or v
  have hvert0 : ∀ u v w, u < v → H.Adj u v → toP (p w) ∈ A u v → w = u ∨ w = v := by
    intro u v w huv hadj hw
    rw [hA u v huv] at hw
    obtain ⟨_, ⟨t, ht, rfl⟩, hz⟩ := hw
    have hz' : arc u v t = p w := toP_injective hz
    obtain ⟨-, -, h0, h1, -⟩ := harc u v huv hadj
    rcases interior u v huv hadj t ht w hz' with rfl | rfl
    · left; exact (hp (h0.symm.trans hz')).symm
    · right; exact (hp (h1.symm.trans hz')).symm
  refine ⟨⟨fun v => toP (p v), toP_injective.comp hp, A, hsymm, ?_, ?_, ?_⟩⟩
  · intro u v hadj
    rcases lt_trichotomy u v with h | rfl | h
    · exact base u v h hadj
    · exact absurd hadj (H.irrefl)
    · rw [hsymm]; exact (base v u h hadj.symm).reverse
  · intro u v w hadj hw
    rcases lt_trichotomy u v with h | rfl | h
    · exact hvert0 u v w h hadj hw
    · exact absurd hadj (H.irrefl)
    · rw [hsymm] at hw; exact (hvert0 v u w h hadj.symm hw).symm
  · -- intersections
    have key : ∀ u v x y, u < v → x < y → H.Adj u v → H.Adj x y → (u, v) ≠ (x, y) →
        ∀ z ∈ A u v, z ∈ A x y → ∃ w, z = toP (p w) ∧ (w = u ∨ w = v) ∧ (w = x ∨ w = y) := by
      intro u v x y huv hxy h1 h2 hne z hz1 hz2
      rw [hA u v huv] at hz1
      rw [hA x y hxy] at hz2
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz1
      obtain ⟨_, ⟨s, hs, rfl⟩, hz⟩ := hz2
      have heq : arc u v t = arc x y s := (toP_injective hz).symm
      obtain ⟨htt, -⟩ := hcross u v x y huv hxy h1 h2 hne t ht s hs heq
      obtain ⟨-, -, h0, h1', -⟩ := harc u v huv h1
      have hvtx : ∃ w, arc u v t = p w ∧ (w = u ∨ w = v) := by
        rcases htt with rfl | rfl
        · exact ⟨u, h0, Or.inl rfl⟩
        · exact ⟨v, h1', Or.inr rfl⟩
      obtain ⟨w, hw, hwuv⟩ := hvtx
      refine ⟨w, by rw [hw], hwuv, ?_⟩
      apply hvert0 x y w hxy h2
      rw [hA x y hxy]
      exact ⟨arc x y s, ⟨s, hs, rfl⟩, by rw [← heq, hw]⟩
    have ord : ∀ u v, H.Adj u v → ∃ a b, a < b ∧ H.Adj a b ∧ s(u, v) = s(a, b) ∧ A u v = A a b := by
      intro u v hadj
      rcases lt_trichotomy u v with h | rfl | h
      · exact ⟨u, v, h, hadj, rfl, rfl⟩
      · exact absurd hadj (H.irrefl)
      · exact ⟨v, u, h, hadj.symm, Sym2.eq_swap, hsymm u v⟩
    intro u v x y h1 h2 hne z hz1 hz2
    obtain ⟨a, b, hab, hadj1, hs1, hA1⟩ := ord u v h1
    obtain ⟨c, d, hcd, hadj2, hs2, hA2⟩ := ord x y h2
    have hne' : (a, b) ≠ (c, d) := by
      rintro ⟨⟩; exact hne (hs1.trans hs2.symm)
    obtain ⟨w, hzw, hw1, hw2⟩ := key a b c d hab hcd hadj1 hadj2 hne' z (hA1 ▸ hz1) (hA2 ▸ hz2)
    refine ⟨w, hzw, ?_, ?_⟩
    · have : w ∈ s(a, b) := by rcases hw1 with rfl | rfl <;> simp
      rw [← hs1] at this; simpa using this
    · have : w ∈ s(c, d) := by rcases hw2 with rfl | rfl <;> simp
      rw [← hs2] at this; simpa using this

end WSPlanar

namespace WSPlanar
variable {V : Type} [Fintype V] [LinearOrder V]

theorem drawing_of_sdraw {H : SimpleGraph V} (D : SDraw H) :
    WilliamsonShmoys.HasPlanarDrawingOn H := by
  classical
  have hpar : ∀ u v, ∃ f : ℝ → Plane, H.Adj u v → ContinuousOn f I ∧ InjOn f I ∧
      f '' I = D.arc u v ∧ f 0 = D.pos u ∧ f 1 = D.pos v := by
    intro u v
    by_cases h : H.Adj u v
    · obtain ⟨f, h1, h2, h3, h4, h5⟩ := D.isArc u v h
      exact ⟨f, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose f hf using hpar
  refine ⟨fun v => ofP (D.pos v), fun u v t => ofP (f u v t), ?_, ?_, ?_⟩
  · intro a b h
    have := congrArg toP h
    simp only [toP_ofP] at this
    exact D.pos_inj this
  · intro u v _ hadj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf u v hadj
    refine ⟨continuous_ofP.comp_continuousOn h1, ?_, by simp [h4], by simp [h5], ?_⟩
    · intro a ha b hb hab
      have := congrArg toP hab
      simp only [toP_ofP] at this
      exact h2 ha hb this
    · intro t ht w hw
      have hw' : f u v t = D.pos w := by
        have := congrArg toP hw; simpa using this
      have hmem : D.pos w ∈ D.arc u v := by rw [← h3, ← hw']; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
      rcases D.vert u v w hadj hmem with rfl | rfl
      · exact absurd (h2 (Ioo_subset_Icc_self ht) zero_mem_I (hw'.trans h4.symm)) (ne_of_gt ht.1)
      · exact absurd (h2 (Ioo_subset_Icc_self ht) one_mem_I (hw'.trans h5.symm)) (ne_of_lt ht.2)
  · intro u v x y huv hxy h1 h2 hne t ht s hs heq
    have heq' : f u v t = f x y s := by
      have := congrArg toP heq; simpa using this
    obtain ⟨a1, a2, a3, a4, a5⟩ := hf u v h1
    obtain ⟨b1, b2, b3, b4, b5⟩ := hf x y h2
    have hsne : s(u, v) ≠ s(x, y) := by
      intro hs'
      rcases Sym2.eq_iff.1 hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact absurd (huv.trans hxy) (lt_irrefl _)
    have hz1 : f u v t ∈ D.arc u v := by rw [← a3]; exact ⟨t, ht, rfl⟩
    have hz2 : f u v t ∈ D.arc x y := by rw [← b3, heq']; exact ⟨s, hs, rfl⟩
    obtain ⟨w, hw, hwuv, hwxy⟩ := D.inter u v x y h1 h2 hsne _ hz1 hz2
    constructor
    · rcases hwuv with rfl | rfl
      · left; exact a2 ht zero_mem_I (hw.trans a4.symm)
      · right; exact a2 ht one_mem_I (hw.trans a5.symm)
    · rcases hwxy with rfl | rfl
      · left; exact b2 hs zero_mem_I (heq'.symm.trans (hw.trans b4.symm))
      · right; exact b2 hs one_mem_I (heq'.symm.trans (hw.trans b5.symm))

end WSPlanar

namespace WSPlanar
variable {V : Type} [Fintype V] [LinearOrder V]
open scoped Graph

/-- The edges of `H`, each stored once with increasing labels. -/
def Edg (H : SimpleGraph V) : Type := {e : V × V // e.1 < e.2 ∧ H.Adj e.1 e.2}

/-- The abstract plane graph of a set-level drawing. -/
def gOf {H : SimpleGraph V} (D : SDraw H) : Graph Plane (Edg H) where
  vertexSet := range D.pos
  IsLink e x y := (x = D.pos e.1.1 ∧ y = D.pos e.1.2) ∨ (x = D.pos e.1.2 ∧ y = D.pos e.1.1)
  isLink_symm := by
    intro e _
    exact ⟨fun x y h => by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink := by
    intro e x y h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact mem_range_self _

theorem gOf_isLink {H : SimpleGraph V} (D : SDraw H) (e : Edg H) :
    (gOf D).IsLink e (D.pos e.1.1) (D.pos e.1.2) := Or.inl ⟨rfl, rfl⟩

theorem gOf_edgeSet {H : SimpleGraph V} (D : SDraw H) : E(gOf D) = univ :=
  eq_univ_of_forall fun e => ⟨_, _, gOf_isLink D e⟩

instance {H : SimpleGraph V} (D : SDraw H) : Graph.Finite (gOf D) where
  finite_vertexSet := finite_range _
  finite_edgeSet := by
    classical
    have : Finite (Edg H) := by unfold Edg; infer_instance
    exact Set.toFinite _

/-- A set-level drawing has a polygonal set-level drawing. -/
theorem exists_polygonal {H : SimpleGraph V} (D : SDraw H) :
    ∃ D' : SDraw H, D'.pos = D.pos ∧ ∀ u v, H.Adj u v → IsPolygonal (D'.arc u v) := by
  classical
  have hpar : ∀ e : Edg H, ∃ f : ℝ → Plane, ContinuousOn f I ∧ InjOn f I ∧
      f '' I = D.arc e.1.1 e.1.2 ∧ f 0 = D.pos e.1.1 ∧ f 1 = D.pos e.1.2 :=
    fun e => D.isArc _ _ e.2.2
  choose f hf using hpar
  have hlink : ∀ e x y, (gOf D).IsLink e x y ↔
      (x = D.pos e.1.1 ∧ y = D.pos e.1.2) ∨ (x = D.pos e.1.2 ∧ y = D.pos e.1.1) := fun _ _ _ =>
    Iff.rfl
  have hdraw : Graph.IsDrawing (gOf D) f := by
    refine ⟨?_, ?_, ?_⟩
    · intro e _
      obtain ⟨h1, h2, -, h4, h5⟩ := hf e
      exact ⟨h1, h2, by rw [h4, h5]; exact gOf_isLink D e⟩
    · intro e x y v hl hv hva
      obtain ⟨w, rfl⟩ := hv
      have hmem : D.pos w ∈ D.arc e.1.1 e.1.2 := by
        rw [← (hf e).2.2.1]; exact hva
      rw [hlink] at hl
      rcases D.vert _ _ w e.2.2 hmem with rfl | rfl <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
    · intro e g _ _ heg p hpe hpg
      have hp1 : p ∈ D.arc e.1.1 e.1.2 := by rw [← (hf e).2.2.1]; exact hpe
      have hp2 : p ∈ D.arc g.1.1 g.1.2 := by rw [← (hf g).2.2.1]; exact hpg
      have hsne : s(e.1.1, e.1.2) ≠ s(g.1.1, g.1.2) := by
        intro hs
        apply heg
        rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Prod.ext h1 h2)
        · exfalso
          have h3 := e.2.1
          rw [h1, h2] at h3
          exact lt_asymm h3 g.2.1
      obtain ⟨w, rfl, hw1, hw2⟩ := D.inter _ _ _ _ e.2.2 g.2.2 hsne p hp1 hp2
      refine ⟨mem_range_self w, ?_, ?_⟩
      · rcases hw1 with rfl | rfl
        · exact ⟨_, gOf_isLink D e⟩
        · exact ⟨D.pos e.1.1, Or.inr ⟨rfl, rfl⟩⟩
      · rcases hw2 with rfl | rfl
        · exact ⟨_, gOf_isLink D g⟩
        · exact ⟨D.pos g.1.1, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨r, hr, hpoly⟩ := Graph.polygonal_redrawing (gOf D) f hdraw
  -- the new arcs
  let key : V → V → Option (Edg H) := fun u v =>
    if h : u < v ∧ H.Adj u v then some ⟨(u, v), h⟩
    else if h' : v < u ∧ H.Adj v u then some ⟨(v, u), h'⟩ else none
  let A : V → V → Set Plane := fun u v =>
    match key u v with
    | some e => Graph.edgeArc r e
    | none => ∅
  have hkey : ∀ u v, H.Adj u v → ∃ e : Edg H, key u v = some e ∧ key v u = some e ∧
      s(u, v) = s(e.1.1, e.1.2) := by
    intro u v hadj
    rcases lt_trichotomy u v with h | rfl | h
    · refine ⟨⟨(u, v), h, hadj⟩, by simp [key, h, hadj], ?_, rfl⟩
      simp [key, h, hadj, not_lt.2 h.le]
    · exact absurd hadj H.irrefl
    · refine ⟨⟨(v, u), h, hadj.symm⟩, ?_, by simp [key, h, hadj.symm], Sym2.eq_swap⟩
      simp [key, h, hadj.symm, not_lt.2 h.le]
  have hAe : ∀ u v, H.Adj u v → ∃ e : Edg H, A u v = Graph.edgeArc r e ∧ A v u = Graph.edgeArc r e ∧
      s(u, v) = s(e.1.1, e.1.2) := by
    intro u v hadj
    obtain ⟨e, h1, h2, h3⟩ := hkey u v hadj
    exact ⟨e, by simp only [A, h1], by simp only [A, h2], h3⟩
  have hsymm : ∀ u v, A u v = A v u := by
    intro u v
    by_cases hadj : H.Adj u v
    · obtain ⟨e, h1, h2, -⟩ := hAe u v hadj; rw [h1, h2]
    · have h1 : key u v = none := by
        simp only [key]; rw [dif_neg (fun h => hadj h.2), dif_neg (fun h => hadj h.2.symm)]
      have h2 : key v u = none := by
        simp only [key]; rw [dif_neg (fun h => hadj h.2.symm), dif_neg (fun h => hadj h.2)]
      simp only [A, h1, h2]
  -- endpoints from the Sym2 equation
  have hends : ∀ u v (e : Edg H), s(u, v) = s(e.1.1, e.1.2) →
      (gOf D).IsLink e (D.pos u) (D.pos v) := by
    intro u v e hs
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact gOf_isLink D e
    · exact Or.inr ⟨rfl, rfl⟩
  refine ⟨⟨D.pos, D.pos_inj, A, hsymm, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro u v hadj
    obtain ⟨e, h1, -, h3⟩ := hAe u v hadj
    rw [h1]; exact hr.edge_isArcBetween (hends u v e h3)
  · intro u v w hadj hw
    obtain ⟨e, h1, -, h3⟩ := hAe u v hadj
    rw [h1] at hw
    rcases hr.vertex_mem_edgeArc (hends u v e h3) (mem_range_self w) hw with h | h
    · exact Or.inl (D.pos_inj h)
    · exact Or.inr (D.pos_inj h)
  · intro u v x y h1 h2 hne z hz1 hz2
    obtain ⟨e, he1, -, he3⟩ := hAe u v h1
    obtain ⟨g, hg1, -, hg3⟩ := hAe x y h2
    rw [he1] at hz1; rw [hg1] at hz2
    have heg : e ≠ g := by
      rintro rfl; exact hne (he3.trans hg3.symm)
    have huniv : ∀ k : Edg H, k ∈ E(gOf D) := fun k => by rw [gOf_edgeSet]; trivial
    obtain ⟨⟨w, rfl⟩, ⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ := hr.edge_inter (huniv e) (huniv g) heg hz1 hz2
    refine ⟨w, rfl, ?_, ?_⟩
    · have hl := hends u v e he3
      rcases (gOf D).eq_or_eq_of_isLink_of_isLink hy1 hl with h | h
      · exact Or.inl (D.pos_inj h)
      · exact Or.inr (D.pos_inj h)
    · have hl := hends x y g hg3
      rcases (gOf D).eq_or_eq_of_isLink_of_isLink hy2 hl with h | h
      · exact Or.inl (D.pos_inj h)
      · exact Or.inr (D.pos_inj h)
  · intro u v hadj
    obtain ⟨e, h1, -, -⟩ := hAe u v hadj
    show IsPolygonal (A u v)
    rw [h1]; exact hpoly e (by rw [gOf_edgeSet]; trivial)

end WSPlanar
end


