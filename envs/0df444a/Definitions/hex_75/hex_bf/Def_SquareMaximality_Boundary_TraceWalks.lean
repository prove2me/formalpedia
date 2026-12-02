-- Prove2me | Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
-- name    : SquareMaximality_Boundary_TraceWalks
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:43:28.707011+00:00
-- url     : https://prove2.me/theorems/75bff179-22ed-440c-ac53-839288f47185
-- title:
--   Trace Walks
-- statement:
--   Definitions and structural lemmas for Trace Walks, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_ea.hex_4e.Thm_SquareMaximality_Boundary_closedPlacementCount_odd
import Theorems.hex_b9.hex_d5.Thm_SquareMaximality_Boundary_det_fourIminusAdjacency_empty
import Theorems.hex_79.hex_8c.Thm_SquareMaximality_Boundary_faceGraph_adj_iff
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_cb.hex_1c.Thm_SquareMaximality_Boundary_mem_walkMeetingStarts
import Theorems.hex_0d.hex_dc.Thm_SquareMaximality_Boundary_normalizedWalkPoint_fst_le_spanX
import Theorems.hex_13.hex_aa.Thm_SquareMaximality_Boundary_normalizedWalkPoint_snd_le_spanY
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_cb.hex_c8.Thm_SquareMaximality_Boundary_walkMinX_le_walkMaxX
import Theorems.hex_96.hex_cf.Thm_SquareMaximality_Boundary_walkMinY_le_walkMaxY
import Theorems.hex_25.hex_8b.Thm_SquareMaximality_ClosedWalk_position_succ
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Boundary.card_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.closedPlacementCount_odd
attribute [local simp] SquareMaximality.Boundary.det_fourIminusAdjacency_empty
attribute [local simp] SquareMaximality.Boundary.faceGraph_adj_iff
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_runStarts
attribute [local simp] SquareMaximality.Boundary.mem_walkMeetingStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open ClosedWalk
def latticePointToPoint (z : LatticePoint) : Point := (z.1, z.2)
theorem faceLattice_adj_iff_step (z w : LatticePoint) :
    faceLattice.Adj z w ↔
      latticePointToPoint w - latticePointToPoint z = Step.east.vector ∨
      latticePointToPoint w - latticePointToPoint z = Step.west.vector ∨
      latticePointToPoint w - latticePointToPoint z = Step.north.vector ∨
      latticePointToPoint w - latticePointToPoint z = Step.south.vector := by
  simp only [faceLattice, natManhattanDist, latticePointToPoint,
    Step.vector_east, Step.vector_west, Step.vector_north, Step.vector_south,
    Prod.mk_sub_mk, Prod.mk.injEq]
  unfold Nat.dist
  omega
theorem exists_step_of_faceLattice_adj (z w : LatticePoint)
    (h : faceLattice.Adj z w) :
    ∃ d : Step,
      latticePointToPoint w - latticePointToPoint z = d.vector := by
  rcases (faceLattice_adj_iff_step z w).mp h with h | h | h | h
  · exact ⟨.east, h⟩
  · exact ⟨.west, h⟩
  · exact ⟨.north, h⟩
  · exact ⟨.south, h⟩
noncomputable def stepOfAdjacent (z w : LatticePoint)
    (h : faceLattice.Adj z w) : Step :=
  Classical.choose (exists_step_of_faceLattice_adj z w h)
theorem stepOfAdjacent_vector (z w : LatticePoint)
    (h : faceLattice.Adj z w) :
    (stepOfAdjacent z w h).vector =
      latticePointToPoint w - latticePointToPoint z := by
  have hc := Classical.choose_spec (exists_step_of_faceLattice_adj z w h)
  exact hc.symm
noncomputable def wordOfFaceWalk {U : Finset LatticePoint}
    {z w : {p // p ∈ U}} (p : (faceGraph U).Walk z w) : Word p.length :=
  fun i => stepOfAdjacent (p.getVert i).1 (p.getVert (i.1 + 1)).1
    (p.adj_getVert_succ i.2)
theorem position_mem_partialSums {n t : ℕ} (omega : Word n) (ht : t ≤ n) :
    position omega t ∈ partialSums omega := by
  exact Finset.mem_image.mpr ⟨t, by simp; omega, rfl⟩
theorem normalizedWalkPoint_toPoint {n : ℕ} (omega : Word n)
    {p : Point} (hp : p ∈ partialSums omega) :
    latticePointToPoint (normalizedWalkPoint omega p) =
      p - (walkMinX omega, walkMinY omega) := by
  have hpX : p.1 ∈ visitedX omega := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hpY : p.2 ∈ visitedY omega := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hx : walkMinX omega ≤ p.1 := Finset.min'_le _ _ hpX
  have hy : walkMinY omega ≤ p.2 := Finset.min'_le _ _ hpY
  apply Prod.ext
  · simp [latticePointToPoint, normalizedWalkPoint, Int.toNat_of_nonneg (sub_nonneg.mpr hx)]
  · simp [latticePointToPoint, normalizedWalkPoint, Int.toNat_of_nonneg (sub_nonneg.mpr hy)]
def placedWalkVertex {n : ℕ} (omega : Word n) (x y t : ℕ) : LatticePoint :=
  let q := normalizedWalkPoint omega (position omega t)
  (x + q.1, y + q.2)
theorem placedWalkVertex_toPoint {n t : ℕ} (omega : Word n)
    (x y : ℕ) (ht : t ≤ n) :
    latticePointToPoint (placedWalkVertex omega x y t) =
      ((x : ℤ), (y : ℤ)) + position omega t -
        (walkMinX omega, walkMinY omega) := by
  have hp := normalizedWalkPoint_toPoint omega (position_mem_partialSums omega ht)
  calc
    latticePointToPoint (placedWalkVertex omega x y t) =
        ((x : ℤ), (y : ℤ)) +
          latticePointToPoint (normalizedWalkPoint omega (position omega t)) := by
      apply Prod.ext <;> simp [placedWalkVertex, latticePointToPoint]
    _ = ((x : ℤ), (y : ℤ)) + position omega t -
          (walkMinX omega, walkMinY omega) := by
      rw [hp]
      abel
theorem placedWalkVertex_step {n t : ℕ} (omega : Word n)
    (x y : ℕ) (ht : t < n) :
    latticePointToPoint (placedWalkVertex omega x y (t + 1)) -
        latticePointToPoint (placedWalkVertex omega x y t) =
      (omega ⟨t, ht⟩).vector := by
  rw [placedWalkVertex_toPoint omega x y (by omega),
    placedWalkVertex_toPoint omega x y (by omega),
    position_succ omega ht]
  abel
theorem placedWalkVertex_adj {n t : ℕ} (omega : Word n)
    (x y : ℕ) (ht : t < n) :
    faceLattice.Adj (placedWalkVertex omega x y t)
      (placedWalkVertex omega x y (t + 1)) := by
  rw [faceLattice_adj_iff_step]
  have hstep := placedWalkVertex_step omega x y ht
  cases h : omega ⟨t, ht⟩ <;> simp_all
theorem placedWalkVertex_mem_faceIndices {n t R S : ℕ} (omega : Word n)
    (x y : ℕ) (ht : t ≤ n)
    (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S) :
    placedWalkVertex omega x y t ∈ faceIndices R S := by
  rw [mem_faceIndices]
  have hp := position_mem_partialSums omega ht
  have hnx := normalizedWalkPoint_fst_le_spanX omega hp
  have hny := normalizedWalkPoint_snd_le_spanY omega hp
  simp only [placedWalkVertex]
  constructor <;> omega
theorem placedWalkVertex_length_eq_zero {n : ℕ} (omega : Word n)
    (x y : ℕ) (hclosed : IsClosed omega) :
    placedWalkVertex omega x y n = placedWalkVertex omega x y 0 := by
  simp only [placedWalkVertex, position_length, position_zero]
  rw [hclosed]
def placedFaceVertex {n R S : ℕ} (omega : Word n) (x y : ℕ)
    (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S) (t : Fin (n + 1)) :
    {p // p ∈ faceIndices R S} :=
  ⟨placedWalkVertex omega x y t.1,
    placedWalkVertex_mem_faceIndices omega x y (by omega) hx hy⟩
def placedFaceSupport {n R S : ℕ} (omega : Word n) (x y : ℕ)
    (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S) :
    List {p // p ∈ faceIndices R S} :=
  List.ofFn (placedFaceVertex omega x y hx hy)
theorem placedFaceSupport_ne_nil {n R S : ℕ} (omega : Word n) (x y : ℕ)
    (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S) :
    placedFaceSupport omega x y hx hy ≠ [] := by
  simp [placedFaceSupport]
theorem placedFaceSupport_isChain {n R S : ℕ} (omega : Word n) (x y : ℕ)
    (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S) :
    (placedFaceSupport omega x y hx hy).IsChain (faceGraph (faceIndices R S)).Adj := by
  unfold placedFaceSupport
  rw [List.isChain_iff_getElem]
  intro i hi
  have hit : i < n := by
    simpa using hi
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact placedWalkVertex_adj omega x y hit
noncomputable def placedFaceWalk {n R S : ℕ} (omega : Word n) (x y : ℕ)
    (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S)
    (hclosed : IsClosed omega) :
    (faceGraph (faceIndices R S)).Walk
      (placedFaceVertex omega x y hx hy ⟨0, by omega⟩)
      (placedFaceVertex omega x y hx hy ⟨0, by omega⟩) := by
  let l := placedFaceSupport omega x y hx hy
  have hn : l ≠ [] := placedFaceSupport_ne_nil omega x y hx hy
  have hc : l.IsChain (faceGraph (faceIndices R S)).Adj :=
    placedFaceSupport_isChain omega x y hx hy
  let p := SimpleGraph.Walk.ofSupport l hn hc
  apply p.copy
  · simp [l, placedFaceSupport]
  · apply Subtype.ext
    simp only [l]
    rw [List.getLast_eq_getElem]
    simp only [placedFaceSupport, List.length_ofFn, Nat.add_sub_cancel,
      List.getElem_ofFn]
    simpa [placedFaceVertex] using
      placedWalkVertex_length_eq_zero omega x y hclosed
@[simp] theorem length_placedFaceWalk {n R S : ℕ} (omega : Word n) (x y : ℕ)
    (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S)
    (hclosed : IsClosed omega) :
    (placedFaceWalk omega x y hx hy hclosed).length = n := by
  unfold placedFaceWalk
  erw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]
  simp [placedFaceSupport]
@[simp] theorem support_placedFaceWalk {n R S : ℕ} (omega : Word n) (x y : ℕ)
    (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S)
    (hclosed : IsClosed omega) :
    (placedFaceWalk omega x y hx hy hclosed).support =
      placedFaceSupport omega x y hx hy := by
  unfold placedFaceWalk
  erw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
theorem exists_position_fst_eq_walkMinX {n : ℕ} (omega : Word n) :
    ∃ t ≤ n, (position omega t).1 = walkMinX omega := by
  have hm := Finset.min'_mem (visitedX omega) (visitedX_nonempty omega)
  rcases Finset.mem_image.mp hm with ⟨p, hp, hpx⟩
  rcases Finset.mem_image.mp hp with ⟨t, ht, htp⟩
  refine ⟨t, by simpa using ht, ?_⟩
  simpa [htp, walkMinX] using hpx
theorem exists_position_fst_eq_walkMaxX {n : ℕ} (omega : Word n) :
    ∃ t ≤ n, (position omega t).1 = walkMaxX omega := by
  have hm := Finset.max'_mem (visitedX omega) (visitedX_nonempty omega)
  rcases Finset.mem_image.mp hm with ⟨p, hp, hpx⟩
  rcases Finset.mem_image.mp hp with ⟨t, ht, htp⟩
  refine ⟨t, by simpa using ht, ?_⟩
  simpa [htp, walkMaxX] using hpx
theorem exists_position_snd_eq_walkMinY {n : ℕ} (omega : Word n) :
    ∃ t ≤ n, (position omega t).2 = walkMinY omega := by
  have hm := Finset.min'_mem (visitedY omega) (visitedY_nonempty omega)
  rcases Finset.mem_image.mp hm with ⟨p, hp, hpy⟩
  rcases Finset.mem_image.mp hp with ⟨t, ht, htp⟩
  refine ⟨t, by simpa using ht, ?_⟩
  simpa [htp, walkMinY] using hpy
theorem exists_position_snd_eq_walkMaxY {n : ℕ} (omega : Word n) :
    ∃ t ≤ n, (position omega t).2 = walkMaxY omega := by
  have hm := Finset.max'_mem (visitedY omega) (visitedY_nonempty omega)
  rcases Finset.mem_image.mp hm with ⟨p, hp, hpy⟩
  rcases Finset.mem_image.mp hp with ⟨t, ht, htp⟩
  refine ⟨t, by simpa using ht, ?_⟩
  simpa [htp, walkMaxY] using hpy
noncomputable def faceWalkStartX {U : Finset LatticePoint}
    {z : {p // p ∈ U}} (p : (faceGraph U).Walk z z) : ℕ :=
  ((z.1.1 : ℤ) + walkMinX (wordOfFaceWalk p)).toNat
noncomputable def faceWalkStartY {U : Finset LatticePoint}
    {z : {p // p ∈ U}} (p : (faceGraph U).Walk z z) : ℕ :=
  ((z.1.2 : ℤ) + walkMinY (wordOfFaceWalk p)).toNat
theorem latticePointToPoint_injective : Function.Injective latticePointToPoint := by
  intro z w h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    change (z.1 : ℤ) = (w.1 : ℤ) at hx
    exact_mod_cast hx
  · have hy := congrArg Prod.snd h
    change (z.2 : ℤ) = (w.2 : ℤ) at hy
    exact_mod_cast hy
theorem Step.vector_injective : Function.Injective Step.vector := by
  intro d e h
  cases d <;> cases e <;> simp_all
theorem getVert_placedFaceWalk {n R S t : ℕ} (omega : Word n) (x y : ℕ)
    (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S)
    (hclosed : IsClosed omega) (ht : t ≤ n) :
    (placedFaceWalk omega x y hx hy hclosed).getVert t =
      placedFaceVertex omega x y hx hy ⟨t, by omega⟩ := by
  rw [SimpleGraph.Walk.getVert_eq_getD_support]
  rw [support_placedFaceWalk]
  unfold placedFaceSupport
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_ofFn, dif_pos (show t < n + 1 by omega)]
  rfl
noncomputable def wordOfFaceWalkN {U : Finset LatticePoint} {n : ℕ}
    {z : {q // q ∈ U}} (p : (faceGraph U).Walk z z)
    (hlen : p.length = n) : Word n :=
  fun i => stepOfAdjacent (p.getVert i).1 (p.getVert (i.1 + 1)).1
    (p.adj_getVert_succ (by omega))
theorem wordOfFaceWalkN_vector {U : Finset LatticePoint} {n : ℕ}
    {z : {q // q ∈ U}} (p : (faceGraph U).Walk z z)
    (hlen : p.length = n) (i : Fin n) :
    (wordOfFaceWalkN p hlen i).vector =
      latticePointToPoint (p.getVert (i.1 + 1)).1 -
        latticePointToPoint (p.getVert i).1 := by
  exact stepOfAdjacent_vector _ _ _
theorem position_wordOfFaceWalkN {U : Finset LatticePoint} {n t : ℕ}
    {z : {q // q ∈ U}} (p : (faceGraph U).Walk z z)
    (hlen : p.length = n) (ht : t ≤ n) :
    position (wordOfFaceWalkN p hlen) t =
      latticePointToPoint (p.getVert t).1 - latticePointToPoint z.1 := by
  induction t with
  | zero => simp [latticePointToPoint]
  | succ t ih =>
      have hlt : t < n := by omega
      rw [position_succ (wordOfFaceWalkN p hlen) hlt, ih (by omega)]
      rw [wordOfFaceWalkN_vector]
      abel
theorem isClosed_wordOfFaceWalkN {U : Finset LatticePoint} {n : ℕ}
    {z : {q // q ∈ U}} (p : (faceGraph U).Walk z z)
    (hlen : p.length = n) : IsClosed (wordOfFaceWalkN p hlen) := by
  change total (wordOfFaceWalkN p hlen) = (0, 0)
  rw [← position_length, position_wordOfFaceWalkN p hlen (le_refl _)]
  rw [← hlen, p.getVert_length]
  exact sub_self _
theorem wordOfFaceWalkN_placedFaceWalk {n R S : ℕ} (omega : Word n)
    (x y : ℕ) (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S)
    (hclosed : IsClosed omega) :
    wordOfFaceWalkN (placedFaceWalk omega x y hx hy hclosed)
      (length_placedFaceWalk omega x y hx hy hclosed) = omega := by
  funext i
  apply Step.vector_injective
  rw [wordOfFaceWalkN_vector]
  rw [getVert_placedFaceWalk omega x y hx hy hclosed (by omega),
    getVert_placedFaceWalk omega x y hx hy hclosed (by omega)]
  exact placedWalkVertex_step omega x y i.2
theorem mem_placedPartialSums_iff_exists_position {n : ℕ} (omega : Word n)
    (x y : ℕ) (q : LatticePoint) :
    q ∈ placedPartialSums omega x y ↔
      ∃ t ≤ n, q = placedWalkVertex omega x y t := by
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    refine ⟨t, by simpa using ht, ?_⟩
    rfl
  · rintro ⟨t, ht, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨normalizedWalkPoint omega (position omega t), ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨position omega t,
      position_mem_partialSums omega ht, rfl⟩
def RootedFaceWalks (U : Finset LatticePoint) (n : ℕ) :=
  Σ z : {q // q ∈ U},
    {p : (faceGraph U).Walk z z // p.length = n}
def MarkedMeetingFaceWalks (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :=
  {q : RootedFaceWalks (faceIndices R S) n //
    ∃ u ∈ q.2.1.support, u.1 ∈ markedFaces R S V}
def ClosedWordPlacements (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :=
  Σ omega : {w : Word n // w ∈ closedWords n},
    {s : Σ _x : ℕ, ℕ // s ∈ walkMeetingStarts R S V omega.1}
noncomputable def placementToMarkedWalk {R S n : ℕ}
    {V : Finset LatticePoint} :
    ClosedWordPlacements R S V n → MarkedMeetingFaceWalks R S V n := by
  intro a
  let omega := a.1.1
  let x := a.2.1.1
  let y := a.2.1.2
  have hs := mem_walkMeetingStarts.mp a.2.2
  have hclosed : IsClosed omega := mem_closedWords.mp a.1.2
  let root := placedFaceVertex omega x y hs.1 hs.2.1 ⟨0, by omega⟩
  let p := placedFaceWalk omega x y hs.1 hs.2.1 hclosed
  refine ⟨⟨root, ⟨p, length_placedFaceWalk omega x y hs.1 hs.2.1 hclosed⟩⟩, ?_⟩
  rcases hs.2.2 with ⟨q, hq⟩
  have hqParts := Finset.mem_inter.mp hq
  rcases (mem_placedPartialSums_iff_exists_position omega x y q).mp hqParts.1 with
    ⟨t, ht, rfl⟩
  refine ⟨placedFaceVertex omega x y hs.1 hs.2.1 ⟨t, by omega⟩, ?_, hqParts.2⟩
  rw [support_placedFaceWalk]
  unfold placedFaceSupport
  rw [List.mem_ofFn]
  exact ⟨⟨t, by omega⟩, rfl⟩
noncomputable def faceWalkStartXN {U : Finset LatticePoint} {n : ℕ}
    {z : {q // q ∈ U}} (p : (faceGraph U).Walk z z)
    (hlen : p.length = n) : ℕ :=
  ((z.1.1 : ℤ) + walkMinX (wordOfFaceWalkN p hlen)).toNat
noncomputable def faceWalkStartYN {U : Finset LatticePoint} {n : ℕ}
    {z : {q // q ∈ U}} (p : (faceGraph U).Walk z z)
    (hlen : p.length = n) : ℕ :=
  ((z.1.2 : ℤ) + walkMinY (wordOfFaceWalkN p hlen)).toNat
theorem faceWalkN_lowerX_nonneg {R S n : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) (hlen : p.length = n) :
    0 ≤ (z.1.1 : ℤ) + walkMinX (wordOfFaceWalkN p hlen) := by
  rcases exists_position_fst_eq_walkMinX (wordOfFaceWalkN p hlen) with
    ⟨t, ht, hmin⟩
  have hpos := congrArg Prod.fst (position_wordOfFaceWalkN p hlen ht)
  have hv : 0 ≤ ((p.getVert t).1.1 : ℤ) := Int.natCast_nonneg _
  simp only [latticePointToPoint, Prod.fst_sub] at hpos
  omega
theorem faceWalkN_lowerY_nonneg {R S n : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) (hlen : p.length = n) :
    0 ≤ (z.1.2 : ℤ) + walkMinY (wordOfFaceWalkN p hlen) := by
  rcases exists_position_snd_eq_walkMinY (wordOfFaceWalkN p hlen) with
    ⟨t, ht, hmin⟩
  have hpos := congrArg Prod.snd (position_wordOfFaceWalkN p hlen ht)
  have hv : 0 ≤ ((p.getVert t).1.2 : ℤ) := Int.natCast_nonneg _
  simp only [latticePointToPoint, Prod.snd_sub] at hpos
  omega
theorem faceWalkStartXN_span_le {R S n : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) (hlen : p.length = n) :
    faceWalkStartXN p hlen + (spanX (wordOfFaceWalkN p hlen) + 1) ≤ R := by
  let omega := wordOfFaceWalkN p hlen
  rcases exists_position_fst_eq_walkMaxX omega with ⟨t, ht, hmax⟩
  have hpos := congrArg Prod.fst (position_wordOfFaceWalkN p hlen ht)
  have hv := (mem_faceIndices.mp (p.getVert t).2).1
  have hminmax := walkMinX_le_walkMaxX omega
  have hlower := faceWalkN_lowerX_nonneg p hlen
  have hdiff : 0 ≤ walkMaxX omega - walkMinX omega := sub_nonneg.mpr hminmax
  have hstartCast : ((faceWalkStartXN p hlen : ℕ) : ℤ) =
      (z.1.1 : ℤ) + walkMinX omega := by
    exact Int.toNat_of_nonneg hlower
  have hspanCast : ((spanX omega : ℕ) : ℤ) =
      walkMaxX omega - walkMinX omega := Int.toNat_of_nonneg hdiff
  simp only [latticePointToPoint, Prod.fst_sub] at hpos
  dsimp only [omega] at *
  have hint : ((faceWalkStartXN p hlen : ℕ) : ℤ) +
      (spanX (wordOfFaceWalkN p hlen) : ℤ) + 1 ≤ (R : ℤ) := by
    rw [hstartCast, hspanCast]
    omega
  exact_mod_cast hint
theorem faceWalkStartYN_span_le {R S n : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) (hlen : p.length = n) :
    faceWalkStartYN p hlen + (spanY (wordOfFaceWalkN p hlen) + 1) ≤ S := by
  let omega := wordOfFaceWalkN p hlen
  rcases exists_position_snd_eq_walkMaxY omega with ⟨t, ht, hmax⟩
  have hpos := congrArg Prod.snd (position_wordOfFaceWalkN p hlen ht)
  have hv := (mem_faceIndices.mp (p.getVert t).2).2
  have hminmax := walkMinY_le_walkMaxY omega
  have hlower := faceWalkN_lowerY_nonneg p hlen
  have hdiff : 0 ≤ walkMaxY omega - walkMinY omega := sub_nonneg.mpr hminmax
  have hstartCast : ((faceWalkStartYN p hlen : ℕ) : ℤ) =
      (z.1.2 : ℤ) + walkMinY omega := by
    exact Int.toNat_of_nonneg hlower
  have hspanCast : ((spanY omega : ℕ) : ℤ) =
      walkMaxY omega - walkMinY omega := Int.toNat_of_nonneg hdiff
  simp only [latticePointToPoint, Prod.snd_sub] at hpos
  dsimp only [omega] at *
  have hint : ((faceWalkStartYN p hlen : ℕ) : ℤ) +
      (spanY (wordOfFaceWalkN p hlen) : ℤ) + 1 ≤ (S : ℤ) := by
    rw [hstartCast, hspanCast]
    omega
  exact_mod_cast hint
theorem placedWalkVertex_wordOfFaceWalkN {R S n t : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) (hlen : p.length = n)
    (ht : t ≤ n) :
    placedWalkVertex (wordOfFaceWalkN p hlen) (faceWalkStartXN p hlen)
        (faceWalkStartYN p hlen) t = (p.getVert t).1 := by
  apply latticePointToPoint_injective
  rw [placedWalkVertex_toPoint (wordOfFaceWalkN p hlen)
    (faceWalkStartXN p hlen) (faceWalkStartYN p hlen) ht]
  rw [position_wordOfFaceWalkN p hlen ht]
  have hx : ((faceWalkStartXN p hlen : ℕ) : ℤ) =
      (z.1.1 : ℤ) + walkMinX (wordOfFaceWalkN p hlen) := by
    exact Int.toNat_of_nonneg (faceWalkN_lowerX_nonneg p hlen)
  have hy : ((faceWalkStartYN p hlen : ℕ) : ℤ) =
      (z.1.2 : ℤ) + walkMinY (wordOfFaceWalkN p hlen) := by
    exact Int.toNat_of_nonneg (faceWalkN_lowerY_nonneg p hlen)
  apply Prod.ext
  · simp only [latticePointToPoint, Prod.fst_sub, Prod.fst_add]
    omega
  · simp only [latticePointToPoint, Prod.snd_sub, Prod.snd_add]
    omega
theorem placedFaceSupport_wordOfFaceWalkN {R S n : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) (hlen : p.length = n) :
    placedFaceSupport (wordOfFaceWalkN p hlen)
        (faceWalkStartXN p hlen) (faceWalkStartYN p hlen)
        (faceWalkStartXN_span_le p hlen) (faceWalkStartYN_span_le p hlen) =
      p.support := by
  apply List.ext_getElem
  · simp [placedFaceSupport, hlen]
  · intro i hi₁ hi₂
    have hi : i ≤ n := by
      simpa [placedFaceSupport] using hi₁
    rw [SimpleGraph.Walk.support_getElem_eq_getVert p]
    dsimp [placedFaceSupport] at hi₁ ⊢
    rw [List.getElem_ofFn]
    apply Subtype.ext
    exact placedWalkVertex_wordOfFaceWalkN p hlen hi
theorem placedFaceWalk_wordOfFaceWalkN {R S n : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) (hlen : p.length = n) :
    (placedFaceWalk (wordOfFaceWalkN p hlen)
      (faceWalkStartXN p hlen) (faceWalkStartYN p hlen)
      (faceWalkStartXN_span_le p hlen) (faceWalkStartYN_span_le p hlen)
      (isClosed_wordOfFaceWalkN p hlen)).copy
        (by
          apply Subtype.ext
          simpa [placedFaceVertex] using
            placedWalkVertex_wordOfFaceWalkN p hlen (Nat.zero_le _))
        (by
          apply Subtype.ext
          simpa [placedFaceVertex] using
            placedWalkVertex_wordOfFaceWalkN p hlen (Nat.zero_le _)) = p := by
  apply SimpleGraph.Walk.support_injective
  rw [SimpleGraph.Walk.support_copy, support_placedFaceWalk]
  exact placedFaceSupport_wordOfFaceWalkN p hlen
theorem faceWalkStartXN_placedFaceWalk {n R S : ℕ} (omega : Word n)
    (x y : ℕ) (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S)
    (hclosed : IsClosed omega) :
    faceWalkStartXN (placedFaceWalk omega x y hx hy hclosed)
      (length_placedFaceWalk omega x y hx hy hclosed) = x := by
  have hword := wordOfFaceWalkN_placedFaceWalk omega x y hx hy hclosed
  have hz := congrArg Prod.fst
    (normalizedWalkPoint_toPoint omega (zero_mem_partialSums omega))
  simp only [latticePointToPoint, Prod.fst_sub] at hz
  unfold faceWalkStartXN
  rw [hword]
  simp only [placedFaceVertex, placedWalkVertex]
  have heq : ((x + (normalizedWalkPoint omega (position omega 0)).1 : ℕ) : ℤ) +
      walkMinX omega = (x : ℤ) := by
    rw [position_zero]
    simp only [Nat.cast_add]
    omega
  rw [heq]
  simp
theorem faceWalkStartYN_placedFaceWalk {n R S : ℕ} (omega : Word n)
    (x y : ℕ) (hx : x + (spanX omega + 1) ≤ R)
    (hy : y + (spanY omega + 1) ≤ S)
    (hclosed : IsClosed omega) :
    faceWalkStartYN (placedFaceWalk omega x y hx hy hclosed)
      (length_placedFaceWalk omega x y hx hy hclosed) = y := by
  have hword := wordOfFaceWalkN_placedFaceWalk omega x y hx hy hclosed
  have hz := congrArg Prod.snd
    (normalizedWalkPoint_toPoint omega (zero_mem_partialSums omega))
  simp only [latticePointToPoint, Prod.snd_sub] at hz
  unfold faceWalkStartYN
  rw [hword]
  simp only [placedFaceVertex, placedWalkVertex]
  have heq : ((y + (normalizedWalkPoint omega (position omega 0)).2 : ℕ) : ℤ) +
      walkMinY omega = (y : ℤ) := by
    rw [position_zero]
    simp only [Nat.cast_add]
    omega
  rw [heq]
  simp
noncomputable def markedWalkToPlacement {R S n : ℕ}
    {V : Finset LatticePoint} :
    MarkedMeetingFaceWalks R S V n → ClosedWordPlacements R S V n := by
  intro a
  let p := a.1.2.1
  let hlen := a.1.2.2
  let omega := wordOfFaceWalkN p hlen
  let x := faceWalkStartXN p hlen
  let y := faceWalkStartYN p hlen
  have hx : x + (spanX omega + 1) ≤ R := faceWalkStartXN_span_le p hlen
  have hy : y + (spanY omega + 1) ≤ S := faceWalkStartYN_span_le p hlen
  refine ⟨⟨omega, mem_closedWords.mpr (isClosed_wordOfFaceWalkN p hlen)⟩,
    ⟨⟨x, y⟩, mem_walkMeetingStarts.mpr ⟨hx, hy, ?_⟩⟩⟩
  rcases a.2 with ⟨u, hu, huM⟩
  rcases (SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu) with
    ⟨t, htu, ht⟩
  have htn : t ≤ n := by omega
  refine ⟨u.1, Finset.mem_inter.mpr ⟨?_, huM⟩⟩
  rw [mem_placedPartialSums_iff_exists_position]
  refine ⟨t, htn, ?_⟩
  rw [placedWalkVertex_wordOfFaceWalkN p hlen htn, htu]
theorem markedWalkToPlacement_placementToMarkedWalk {R S n : ℕ}
    {V : Finset LatticePoint} (a : ClosedWordPlacements R S V n) :
    markedWalkToPlacement (placementToMarkedWalk a) = a := by
  rcases a with ⟨⟨omega, homega⟩, ⟨⟨x, y⟩, hs⟩⟩
  have hs' := mem_walkMeetingStarts.mp hs
  have hclosed := mem_closedWords.mp homega
  let b := markedWalkToPlacement
    (placementToMarkedWalk ⟨⟨omega, homega⟩, ⟨⟨x, y⟩, hs⟩⟩)
  change b = ⟨⟨omega, homega⟩, ⟨⟨x, y⟩, hs⟩⟩
  have hw : b.1 = ⟨omega, homega⟩ := by
    apply Subtype.ext
    exact wordOfFaceWalkN_placedFaceWalk omega x y hs'.1 hs'.2.1 hclosed
  apply Sigma.ext hw
  apply (Subtype.heq_iff_coe_eq (fun s => by
    have hwval := congrArg Subtype.val hw
    rw [hwval])).mpr
  apply Sigma.ext
  · exact faceWalkStartXN_placedFaceWalk omega x y hs'.1 hs'.2.1 hclosed
  · rw [heq_iff_eq]
    exact faceWalkStartYN_placedFaceWalk omega x y hs'.1 hs'.2.1 hclosed
theorem walkLengthSubtype_heq_of_copy_eq {V : Type*} {G : SimpleGraph V}
    {u v : V} {n : ℕ}
    (a : {p : G.Walk u u // p.length = n})
    (b : {p : G.Walk v v // p.length = n}) (h : u = v)
    (hc : a.1.copy h h = b.1) : a ≍ b := by
  subst v
  rw [heq_iff_eq]
  apply Subtype.ext
  simpa using hc
theorem placementToMarkedWalk_markedWalkToPlacement {R S n : ℕ}
    {V : Finset LatticePoint} (a : MarkedMeetingFaceWalks R S V n) :
    placementToMarkedWalk (markedWalkToPlacement a) = a := by
  rcases a with ⟨⟨z, ⟨p, hlen⟩⟩, hmeet⟩
  apply Subtype.ext
  have hroot :
      placedFaceVertex (wordOfFaceWalkN p hlen)
          (faceWalkStartXN p hlen) (faceWalkStartYN p hlen)
          (faceWalkStartXN_span_le p hlen) (faceWalkStartYN_span_le p hlen)
          ⟨0, by omega⟩ = z := by
    apply Subtype.ext
    simpa [placedFaceVertex] using
      placedWalkVertex_wordOfFaceWalkN p hlen (Nat.zero_le _)
  apply Sigma.ext hroot
  apply walkLengthSubtype_heq_of_copy_eq _ _ hroot
  exact placedFaceWalk_wordOfFaceWalkN p hlen
def unmarkedFaceInclusion (R S : ℕ) (V : Finset LatticePoint) :
    {q // q ∈ unmarkedFaces R S V} → {q // q ∈ faceIndices R S} :=
  fun q => ⟨q.1, (mem_unmarkedFaces.mp q.2).1⟩
def unmarkedFaceHom (R S : ℕ) (V : Finset LatticePoint) :
    faceGraph (unmarkedFaces R S V) →g faceGraph (faceIndices R S) where
  toFun := unmarkedFaceInclusion R S V
  map_rel' h := h
noncomputable def restrictToUnmarked {R S : ℕ} {V : Finset LatticePoint}
    {z w : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z w)
    (hall : ∀ u ∈ p.support, u.1 ∈ unmarkedFaces R S V) :
    (faceGraph (unmarkedFaces R S V)).Walk
      ⟨z.1, hall z p.start_mem_support⟩
      ⟨w.1, hall w p.end_mem_support⟩ := by
  induction p with
  | nil => exact .nil
  | @cons u v w huv p ih =>
      have huv' : (faceGraph (unmarkedFaces R S V)).Adj
          ⟨u.1, hall u (by simp)⟩ ⟨v.1, hall v (by simp)⟩ := huv
      apply SimpleGraph.Walk.cons huv'
      exact ih (fun q hq => hall q (by simp [hq]))
theorem support_map_restrictToUnmarked {R S : ℕ} {V : Finset LatticePoint}
    {z w : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z w)
    (hall : ∀ u ∈ p.support, u.1 ∈ unmarkedFaces R S V) :
    ((restrictToUnmarked p hall).map (unmarkedFaceHom R S V)).support = p.support := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
      let huv' : (faceGraph (unmarkedFaces R S V)).Adj
          ⟨u.1, hall u (by simp)⟩ ⟨v.1, hall v (by simp)⟩ := huv
      change ((SimpleGraph.Walk.cons huv'
        (restrictToUnmarked p (fun q hq => hall q (by simp [hq])))).map
          (unmarkedFaceHom R S V)).support = (SimpleGraph.Walk.cons huv p).support
      rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_cons, ih]
      congr 1
@[simp] theorem length_restrictToUnmarked {R S : ℕ}
    {V : Finset LatticePoint} {z w : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z w)
    (hall : ∀ u ∈ p.support, u.1 ∈ unmarkedFaces R S V) :
    (restrictToUnmarked p hall).length = p.length := by
  have h := congrArg List.length (support_map_restrictToUnmarked p hall)
  simpa using h
def AllUnmarkedFaceWalks (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :=
  {q : RootedFaceWalks (faceIndices R S) n //
    ∀ u ∈ q.2.1.support, u.1 ∈ unmarkedFaces R S V}
noncomputable def liftUnmarkedRootedWalk {R S n : ℕ}
    {V : Finset LatticePoint} :
    RootedFaceWalks (unmarkedFaces R S V) n → AllUnmarkedFaceWalks R S V n := by
  rintro ⟨z, ⟨p, hlen⟩⟩
  have hl : (p.map (unmarkedFaceHom R S V)).length = n := by
    rw [SimpleGraph.Walk.length_map]
    exact hlen
  refine ⟨⟨(unmarkedFaceHom R S V) z,
    ⟨p.map (unmarkedFaceHom R S V), hl⟩⟩, ?_⟩
  intro u hu
  rw [SimpleGraph.Walk.support_map] at hu
  rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
  exact v.2
noncomputable def restrictUnmarkedRootedWalk {R S n : ℕ}
    {V : Finset LatticePoint} :
    AllUnmarkedFaceWalks R S V n → RootedFaceWalks (unmarkedFaces R S V) n := by
  intro a
  let p := a.1.2.1
  let hall := a.2
  exact ⟨⟨a.1.1.1, hall a.1.1 p.start_mem_support⟩,
    ⟨restrictToUnmarked p hall, by simpa using a.1.2.2⟩⟩
noncomputable instance rootedFaceWalksFintype (U : Finset LatticePoint) (n : ℕ) :
    Fintype (RootedFaceWalks U n) := by
  unfold RootedFaceWalks
  infer_instance
noncomputable instance allUnmarkedFaceWalksFintype (R S : ℕ)
    (V : Finset LatticePoint) (n : ℕ) :
    Fintype (AllUnmarkedFaceWalks R S V n) := by
  unfold AllUnmarkedFaceWalks
  infer_instance
theorem mem_unmarkedFaces_iff_not_mem_markedFaces {R S : ℕ}
    {V : Finset LatticePoint} {u : LatticePoint}
    (hu : u ∈ faceIndices R S) :
    u ∈ unmarkedFaces R S V ↔ u ∉ markedFaces R S V := by
  simp [unmarkedFaces, hu]
theorem allUnmarked_iff_not_meetsMarked {R S n : ℕ}
    {V : Finset LatticePoint} (q : RootedFaceWalks (faceIndices R S) n) :
    (∀ u ∈ q.2.1.support, u.1 ∈ unmarkedFaces R S V) ↔
      ¬ ∃ u ∈ q.2.1.support, u.1 ∈ markedFaces R S V := by
  constructor
  · intro hall ⟨u, hu, huM⟩
    exact (mem_unmarkedFaces_iff_not_mem_markedFaces u.2).mp (hall u hu) huM
  · intro hnone u hu
    apply (mem_unmarkedFaces_iff_not_mem_markedFaces u.2).mpr
    exact fun huM => hnone ⟨u, hu, huM⟩
def notMeetingEquivAllUnmarked (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    {q : RootedFaceWalks (faceIndices R S) n //
      ¬ ∃ u ∈ q.2.1.support, u.1 ∈ markedFaces R S V} ≃
      AllUnmarkedFaceWalks R S V n where
  toFun q := ⟨q.1, (allUnmarked_iff_not_meetsMarked q.1).mpr q.2⟩
  invFun q := ⟨q.1, (allUnmarked_iff_not_meetsMarked q.1).mp q.2⟩
  left_inv q := by apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; rfl
noncomputable instance markedMeetingFaceWalksFintype (R S : ℕ)
    (V : Finset LatticePoint) (n : ℕ) :
    Fintype (MarkedMeetingFaceWalks R S V n) := by
  unfold MarkedMeetingFaceWalks
  infer_instance
noncomputable instance closedWordPlacementsFintype (R S : ℕ)
    (V : Finset LatticePoint) (n : ℕ) :
    Fintype (ClosedWordPlacements R S V n) := by
  unfold ClosedWordPlacements
  infer_instance
noncomputable def closedWordPlacementsEquivMarkedMeeting
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    ClosedWordPlacements R S V n ≃ MarkedMeetingFaceWalks R S V n where
  toFun := placementToMarkedWalk
  invFun := markedWalkToPlacement
  left_inv := markedWalkToPlacement_placementToMarkedWalk
  right_inv := placementToMarkedWalk_markedWalkToPlacement
end Boundary
end SquareMaximality


