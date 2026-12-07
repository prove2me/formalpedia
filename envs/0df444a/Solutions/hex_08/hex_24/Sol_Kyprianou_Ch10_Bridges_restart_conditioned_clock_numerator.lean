-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.restart_conditioned_clock_numerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:43:12.685579+00:00
-- url     : https://prove2.me/submissions/40c79cd0-02c5-4216-9cd4-3843b814c587

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_30.hex_15.Thm_Kyprianou_Ch10_Bridges_exponential_clock_observation_numerator
import Theorems.hex_0b.hex_6d.Thm_Kyprianou_Ch10_Bridges_clean_prepassage_past_measurable
import Theorems.hex_5a.hex_ec.Thm_Kyprianou_Ch10_Bridges_clean_state_at_observation
import Theorems.hex_10.hex_1e.Thm_Kyprianou_Ch10_Bridges_clock_cutoff_restart_pathwise
import Theorems.hex_2b.hex_88.Thm_Kyprianou_Ch10_Bridges_rational_path_passage_measurable
import Theorems.hex_39.hex_f1.Thm_Kyprianou_Ch10_Bridges_reflected_future_kernel_mean
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDConditioning (expClockProduct clockObservation clockSurvival levyNaturalPast)
open Kyprianou.Ch10.Bridges

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (x t q : Time) (ht : 0 < t) (hq : 0 < q)
    (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy (X.law (x : ℝ)) F)
    (hF : ∀ s, F s = levyNaturalPast X s)
    (hL : ∀ s w, L.X s w = X.path 0 w - X.path s w)
    (hψ : ∀ θ : Time, L.ψ (θ : ℝ) = Mechanism.psi T θ)
    (A : Set Ω) (hA : MeasurableSet[levyNaturalPast X t] A) :
    let Z := fun w => if (t : Mass) < Levy.firstStrictNegative X.path w then
      Real.toNNReal (X.path t w) else 0
    let φ := (Progeny.rightInverse (Mechanism.psi T) q).toNNReal
    (expClockProduct (X.law (x : ℝ)) q) (clockObservation t A ∩ clockSurvival X) =
      expNegMass q (t : Mass) * (∫⁻ w in A, 1 - expNegMass φ (Z w : Mass) ∂X.law (x : ℝ)) := by
  classical
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability _
  let φ := (Progeny.rightInverse (Mechanism.psi T) q).toNNReal
  let τ := Levy.firstStrictNegative X.path
  let Z := fun w => if (t : Mass) < τ w then Real.toNNReal (X.path t w) else 0
  let Y := fun w => Real.toNNReal (X.path t w)
  let D := {w | (∀ s : Time, s < t → 0 ≤ X.path s w) ∧ 0 ≤ X.path t w}
  let C := A ∩ D
  let V := fun w u => L.X (t+u) w - L.X t w
  let R := fun (y : Time) (v : Time → ℝ) =>
    sInf ((fun a : ℚ => (Real.toNNReal (a : ℝ) : Mass)) ''
      {a : ℚ | (y : ℝ) < v (Real.toNNReal (a : ℝ))})
  obtain ⟨_,hPast,hCoord⟩ := levy_real_natural_history_is_increasing X
  have hAm := hPast t A hA
  have hD : MeasurableSet[levyNaturalPast X t] D :=
    (clean_prepassage_past_measurable X hX t).inter
      (measurableSet_le measurable_const (hCoord t t le_rfl))
  have hC : MeasurableSet[F t] C := by rw [hF]; exact hA.inter hD
  have hCm := F.le t C hC
  have hY : Measurable[F t] Y := by
    rw [hF]; exact continuous_real_toNNReal.measurable.comp (hCoord t t le_rfl)
  have hV : Measurable V := measurable_pi_lambda _ fun u =>
    ((L.adapted _).mono (F.le _) le_rfl).sub ((L.adapted _).mono (F.le _) le_rfl)
  have hYm : Measurable Y := hY.mono (F.le t) le_rfl
  have hR : Measurable (fun p : Time × (Time → ℝ) => R p.1 p.2) :=
    rational_path_passage_measurable.1.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)
  have hK : Measurable (expNegMass q) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hterm : Measurable (fun w => (1 : Mass) - expNegMass q (R (Y w) (V w))) :=
    measurable_const.sub (hK.comp (hR.comp (hYm.prodMk hV)))
  have hτ := actualFirstStrictNegativeMeasurable X hX
  have hS : clockObservation t A ∩ clockSurvival X =
      {p : Ω × ℝ | p.1 ∈ A ∧ (t : ℝ) < p.2 ∧ (Real.toNNReal p.2 : Mass) < τ p.1} := by
    ext p; simp [clockObservation,clockSurvival,τ,and_assoc]
  change (expClockProduct P q) (clockObservation t A ∩ clockSurvival X) =
      expNegMass q (t : Mass) * (∫⁻ w in A, 1 - expNegMass φ (Z w : Mass) ∂P)
  rw [hS,exponential_clock_observation_numerator P τ hτ q t hq A hAm]
  calc
    _ = ∫⁻ w in C, expNegMass q (t : Mass) * (1 - expNegMass q (R (Y w) (V w))) ∂P := by
      rw [← lintegral_indicator hAm,← lintegral_indicator hCm]
      apply lintegral_congr
      intro w
      have hw := clock_cutoff_restart_pathwise X.path w (hX.1 w) t q
      have hVw : V w = fun r => X.path t w - X.path (t+r) w := by
        funext r
        dsimp [V]
        rw [hL,hL]
        ring
      by_cases hAw : w ∈ A
      · by_cases hDw : w ∈ D
        · have hCw : w ∈ C := ⟨hAw,hDw⟩
          have hn : 0 ≤ X.path t w := hDw.2
          have hYw : (Y w : ℝ) = X.path t w := Real.coe_toNNReal _ hn
          rw [indicator_of_mem hAw,indicator_of_mem hCw]
          have hc : (∀ s : Time, s < t → 0 ≤ X.path s w) ∧ 0 ≤ X.path t w := hDw
          dsimp only at hw
          rw [if_pos hc] at hw
          simpa only [τ,R,hVw,hYw] using hw
        · have hCw : w ∉ C := fun h => hDw h.2
          rw [indicator_of_mem hAw,indicator_of_notMem hCw]
          have hc : ¬ ((∀ s : Time, s < t → 0 ≤ X.path s w) ∧ 0 ≤ X.path t w) := hDw
          dsimp only at hw
          rw [if_neg hc] at hw
          simpa only [τ] using hw
      · have hCw : w ∉ C := fun h => hAw h.1
        rw [indicator_of_notMem hAw,indicator_of_notMem hCw]
    _ = expNegMass q (t : Mass) * (∫⁻ w in C, 1 - expNegMass q (R (Y w) (V w)) ∂P) :=
      lintegral_const_mul _ hterm
    _ = expNegMass q (t : Mass) * (∫⁻ w in C, 1 - expNegMass φ (Y w : Mass) ∂P) := by
      rw [reflected_future_kernel_mean P F L T hk hg hψ q t hq Y C hY hC]
    _ = _ := by
      congr 1
      rw [← lintegral_indicator hCm,← lintegral_indicator hAm]
      apply lintegral_congr
      intro w
      have hh : Z w = if w ∈ D then Y w else 0 := by
        have hh' := (clean_state_at_observation X hX t ht w).symm
        by_cases hc : (∀ s : Time, s < t → 0 ≤ X.path s w) ∧ 0 ≤ X.path t w
        · have hD' : w ∈ D := hc
          rw [if_pos hD']
          rw [if_pos hc] at hh'
          by_cases ht' : (t : Mass) < Levy.firstStrictNegative X.path w
          · simp [Z,τ,Y,ht']
          · simpa [Z,τ,Y,ht'] using hh'
        · have hD' : w ∉ D := hc
          rw [if_neg hD']
          rw [if_neg hc] at hh'
          by_cases ht' : (t : Mass) < Levy.firstStrictNegative X.path w
          · simpa [Z,τ,Y,ht'] using hh'
          · simp [Z,τ,ht']
      by_cases hAw : w ∈ A
      · by_cases hDw : w ∈ D
        · have hCw : w ∈ C := ⟨hAw,hDw⟩
          simp [hh,hDw,hCw,hAw]
        · have hCw : w ∉ C := fun h => hDw h.2
          simp [hh,hDw,hCw,hAw,expNegMass]
      · have hCw : w ∉ C := fun h => hAw h.1
        rw [indicator_of_notMem hCw,indicator_of_notMem hAw]
