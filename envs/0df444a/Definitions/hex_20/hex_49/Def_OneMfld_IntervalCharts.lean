-- Prove2me | Definitions.hex_20.hex_49.Def_OneMfld_IntervalCharts
-- name    : OneMfld_IntervalCharts
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:33:21.000937+00:00
-- url     : https://prove2.me/theorems/20499688-e30c-4f83-b83e-ac95a13d6789
-- title:
--   Interval Charts
-- statement:
--   Definitions and structural lemmas for Interval Charts, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/IntervalCharts.lean

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_68.hex_72.Def_OneMfld_NiceCharts
import Theorems.hex_a3.hex_bf.Thm_classify_connected_nnreal_interval

set_option autoImplicit true
class IntervalChartedSpace (M : Type*) [TopologicalSpace M] extends ChartedSpace NNReal M where
  is_interval (φ : OpenPartialHomeomorph M NNReal) (h : φ ∈ atlas) : (∃ x y, (Set.Ioo x y = φ.target)) ∨ (∃ x, (Set.Iio x = φ.target))
variable
  {M : Type*}
  [TopologicalSpace M]
theorem ioi_unbounded (x : NNReal) : ¬ Bornology.IsBounded (Set.Ioi x) := by
  intro h
  have h' : BddBelow (Set.Ioi x) ∧ BddAbove (Set.Ioi x) :=
    (isBounded_iff_bddBelow_bddAbove (s := Set.Ioi x)).1 h
  exact (not_bddAbove_Ioi x) h'.2
theorem univ_unbounded : ¬ Bornology.IsBounded (Set.univ : Set NNReal) := by
  intro h
  -- On an `IsOrderBornology`, bounded ⇔ bddBelow ∧ bddAbove.
  have h' :
      BddBelow (Set.univ : Set NNReal) ∧
      BddAbove (Set.univ : Set NNReal) :=
    (isBounded_iff_bddBelow_bddAbove
      (s := (Set.univ : Set NNReal))).1 h
  -- But `univ` is not bounded above on a `NoTopOrder` type like `NNReal`.
  exact not_bddAbove_univ h'.2
@[instance_reducible] noncomputable def interval_charted (ht : NicelyChartedSpace NNReal M) : IntervalChartedSpace M where
  chartAt := ht.chartAt
  atlas := ht.atlas
  mem_chart_source := ht.mem_chart_source
  chart_mem_atlas := ht.chart_mem_atlas
  is_interval (φ : OpenPartialHomeomorph M NNReal) := by
    intro h
    have bounded := ht.is_bounded φ h
    have connected := ht.is_connected φ h

    have c := classify_connected_nnreal_interval (φ.target) (φ.open_target) (isConnected_iff_connectedSpace.mpr connected)
    rcases c with (h|h|h|h)
    · left ; assumption
    · right ; assumption
    · exfalso
      rcases h with ⟨x,h⟩
      apply ioi_unbounded x
      rw [h]
      exact bounded
    · exfalso
      apply univ_unbounded
      rw [←h]
      exact bounded


