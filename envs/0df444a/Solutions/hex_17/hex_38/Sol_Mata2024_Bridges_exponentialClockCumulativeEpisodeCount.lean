-- Prove2me | solution 1 for Mata2024.Bridges.exponentialClockCumulativeEpisodeCount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:53:14.668451+00:00
-- url     : https://prove2.me/submissions/7b964668-f3b4-409e-a897-eeefc658e995

import Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0<q) (A : ℕ→Ω→ℝ≥0∞) (hmA : ∀ n,Measurable (A n)) :
    let G (z : Ω×ℝ) := ∑' n, if A n z.1 ≤ (z.2.toNNReal:ℝ≥0∞) then (1:ℝ≥0∞) else 0
    Measurable G ∧ (∫⁻ z,G z ∂P.prod (expMeasure q)) =
      ∑' n,∫⁻ ω,ENNReal.ofReal (disc q (A n ω)) ∂P := by
  dsimp only
  let μ := expMeasure q
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hq
  let F (n : ℕ) (z : Ω×ℝ) := if A n z.1 ≤ (z.2.toNNReal:ℝ≥0∞) then (1:ℝ≥0∞) else 0
  have hmF (n : ℕ) : Measurable (F n) := Measurable.ite
    (measurableSet_le ((hmA n).comp measurable_fst)
      (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp measurable_snd)))
    measurable_const measurable_const
  refine ⟨Measurable.tsum hmF,?_⟩
  rw [lintegral_tsum (fun n => (hmF n).aemeasurable)]
  congr 1
  funext n
  rw [lintegral_prod _ (hmF n).aemeasurable]
  apply lintegral_congr
  intro ω
  let T := A n ω
  change (∫⁻ t, F n (ω,t) ∂μ) = ENNReal.ofReal (disc q T)
  by_cases h : T = ⊤
  · have H (t : ℝ) : F n (ω,t) = 0 := by
      change (if T ≤ (t.toNNReal:ℝ≥0∞) then _ else _) = _
      simp [h]
    rw [h]
    change (∫⁻ t, F n (ω,t) ∂μ) = ENNReal.ofReal (disc q (⊤ : WithTop ℝ≥0))
    simp [H,disc]
  · let t := T.toNNReal
    have e : T = (t:ℝ≥0∞) := (ENNReal.coe_toNNReal h).symm
    by_cases hz : t=0
    · have H (s : ℝ) : F n (ω,s) = 1 := by
        change (if T ≤ (s.toNNReal:ℝ≥0∞) then _ else _) = _
        simp [e,hz]
      rw [show T = 0 by simpa [hz] using e]
      change (∫⁻ t, F n (ω,t) ∂μ) = ENNReal.ofReal (disc q (0 : WithTop ℝ≥0))
      simp [H,disc,WithTop.zero_ne_top]
    · have ht : 0<t := pos_iff_ne_zero.mpr hz
      have H (s : ℝ) : F n (ω,s) = (Ici (t:ℝ)).indicator (fun _ => (1:ℝ≥0∞)) s := by
        change (if T ≤ (s.toNNReal:ℝ≥0∞) then _ else _) = _
        simp only [e,ENNReal.coe_le_coe,indicator_apply,mem_Ici,Real.le_toNNReal_iff_coe_le' ht]
      have hn : μ {(t:ℝ)} = 0 := by
        exact (withDensity_absolutelyContinuous _ _) (by simp : (volume : Measure ℝ) {(t:ℝ)} = 0)
      rw [lintegral_congr H,lintegral_indicator measurableSet_Ici,lintegral_const,
        Measure.restrict_apply_univ,one_mul,← measure_congr (Ioi_ae_eq_Ici' hn)]
      rw [(Mata2024.Bridges.exponentialRealSurvival q hq).1 _ t.coe_nonneg]
      rw [e]
      change ENNReal.ofReal (Real.exp (-q*(t:ℝ))) =
        ENNReal.ofReal (disc q (t : WithTop ℝ≥0))
      rw [disc,if_neg (WithTop.coe_ne_top (a:=t)),WithTop.untopD_coe]
