-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.clean_prepassage_past_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:23:28.358977+00:00
-- url     : https://prove2.me/submissions/8c446732-5f0b-4c53-876f-d2090ad929d8

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (t : Time) :
    MeasurableSet[levyNaturalPast X t] {w | ∀ r : Time, r < t → 0 ≤ X.path r w} := by
  let Q := {q : ℚ // Real.toNNReal (q : ℝ) < t}
  let E (q : Q) := {w : Ω | X.path (Real.toNNReal (q.1 : ℝ)) w < 0}
  have hEq : {w | ∀ r : Time, r < t → 0 ≤ X.path r w} = (⋃ q : Q, E q)ᶜ := by
    ext w
    change (∀ r : Time, r < t → 0 ≤ X.path r w) ↔ w ∉ ⋃ q : Q, E q
    constructor
    · rintro h hw
      obtain ⟨q,hq⟩ := mem_iUnion.mp hw
      exact (not_lt_of_ge (h _ q.2)) hq
    · intro hn r hr
      by_contra! hneg
      have hT : ∀ᶠ s : Time in nhdsWithin r (Ici r), s < t :=
        nhdsWithin_le_nhds (gt_mem_nhds hr)
      have hN := (hX.1 w r).eventually (gt_mem_nhds hneg)
      obtain ⟨d,hd,hball⟩ := Metric.mem_nhdsWithin_iff.mp (hT.and hN)
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (r : ℝ) < (r : ℝ) + d by linarith)
      let s := Real.toNNReal (q : ℝ)
      have hs : (s : ℝ) = q := Real.coe_toNNReal _ (r.coe_nonneg.trans hq.le)
      have hrs : r ≤ s := by rw [← NNReal.coe_le_coe,hs];exact hq.le
      have hDist : s ∈ Metric.ball r d := by
        rw [Metric.mem_ball,NNReal.dist_eq,hs,abs_of_nonneg (sub_nonneg.mpr hq.le)]
        linarith
      obtain ⟨hst,hsN⟩ := hball ⟨hDist,hrs⟩
      exact hn (mem_iUnion.mpr ⟨⟨q,hst⟩,hsN⟩)
  rw [hEq]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro q
  exact measurableSet_lt
    ((Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.2 _ _ q.2.le)
    measurable_const
