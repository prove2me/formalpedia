-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.growing_driver_conditioning_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:45:40.480562+00:00
-- url     : https://prove2.me/submissions/e212bc83-aa8b-4306-98d0-8ecbc95f94eb

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_c4.hex_8b.Thm_Kyprianou_Ch10_Bridges_actual_reflected_levy_model
import Theorems.hex_f9.hex_51.Thm_Kyprianou_Ch10_Bridges_same_law_first_strict_negative_laplace
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_8f.hex_25.Thm_Kyprianou_Ch10_Bridges_conditionedAliveDensityMeasurable
import Theorems.hex_f3.hex_26.Thm_Kyprianou_Ch10_Bridges_exponential_clock_survival_equals_one_minus_passage_laplace
import Theorems.hex_08.hex_24.Thm_Kyprianou_Ch10_Bridges_restart_conditioned_clock_numerator
import Theorems.hex_16.hex_ce.Thm_Kyprianou_Ch10_Bridges_clock_ratio_forces_limit
import Theorems.hex_7e.hex_ab.Thm_Kyprianou_Ch10_Grey_non_supercritical_right_inverse_tends_to_zero
import Theorems.hex_b8.hex_35.Thm_Kyprianou_Ch10_Grey_positive_right_inverse_has_finite_positive_root

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDConditioning (expClockProduct clockObservation clockSurvival
  conditional survivalRatio levyNaturalPast levyAliveLawAt levyDensity)
open Kyprianou.Ch10.Bridges

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hn : ¬ SupercriticalMechanism (Mechanism.psi T)) (x t : Time) (hx : 0 < x) (ht : 0 < t)
    (A : Set Ω) (hA : MeasurableSet[levyNaturalPast X t] A) :
    Tendsto (fun q : Time => survivalRatio X x t q A)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (levyAliveLawAt X x t A)) := by
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability _
  let Φ := fun q : Time => (Progeny.rightInverse (Mechanism.psi T) q).toNNReal
  let τ := Levy.firstStrictNegative X.path
  let Z := fun w => if (t : Mass) < τ w then Real.toNNReal (X.path t w) else 0
  have hτ : Measurable τ := actualFirstStrictNegativeMeasurable X hX
  have hZ : Measurable Z :=
    Measurable.ite (measurableSet_lt measurable_const hτ)
      (continuous_real_toNNReal.measurable.comp (X.coordinate_measurable t)) measurable_const
  have hΦ0 (q : Time) (hq : 0 < q) : 0 < Φ q := by
    obtain ⟨r,hr,_,hInv⟩ := Kyprianou.Ch10.Grey.positive_right_inverse_has_finite_positive_root T hk hg q hq
    simpa only [Φ,hInv,ENNReal.toNNReal_coe] using hr
  have hΦ : Tendsto Φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [Φ,Function.comp_def,ENNReal.toNNReal_zero] using
        (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp
          (Kyprianou.Ch10.Grey.non_supercritical_right_inverse_tends_to_zero T hk hg hn)
    · exact eventually_nhdsWithin_of_forall (fun _ hp => hΦ0 _ hp)
  have hU (q : Time) (_ : 0 < q) : survivalRatio X x t q univ ≤ 1 := by
    unfold survivalRatio conditional
    apply ENNReal.div_le_of_le_mul
    rw [one_mul]
    exact measure_mono inter_subset_right
  obtain ⟨F,L,hF,hLX,hψ⟩ := actual_reflected_levy_model X T hX hL hk (x : ℝ)
  have hEq (q : Time) (hq : 0 < q) (B : Set Ω) (hB : MeasurableSet[levyNaturalPast X t] B) :
      survivalRatio X x t q B = expNegMass q (t : Mass) *
        ((∫⁻ w in B, 1 - expNegMass (Φ q) (Z w : Mass) ∂P) /
          (1 - expNegMass (Φ q) (x : Mass))) := by
    unfold survivalRatio conditional
    have hDen : expClockProduct P q (clockSurvival X) = 1 - expNegMass (Φ q) (x : Mass) := by
      change expClockProduct P q {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1} = _
      rw [exponential_clock_survival_equals_one_minus_passage_laplace P τ hτ q hq]
      rw [same_law_first_strict_negative_laplace X T hX hL hk hg x q hq]
    rw [show X.law (x : ℝ) = P from rfl,hDen]
    rw [restart_conditioned_clock_numerator X T hX hk hg x t q ht hq F L hF hLX hψ B hB, mul_div_assoc]
  have H := (clock_ratio_forces_limit P Z hZ x t hx Φ hΦ {B | MeasurableSet[levyNaturalPast X t] B}
    (@MeasurableSet.univ Ω (levyNaturalPast X t)) (fun q B => survivalRatio X x t q B) hU hEq).2 A hA
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [(conditionedAliveDensityMeasurable X hX x t).2 A hA]
  have he (w : Ω) : ENNReal.ofReal ((Z w : ℝ) / (x : ℝ)) = levyDensity X x t w := by
    by_cases hw : (t : Mass) < τ w
    · have hn : 0 ≤ X.path t w := by
        by_contra! hh
        have h := sInf_le (show (t : Mass) ∈ {s : Mass | s ≠ ⊤ ∧ X.path s.toNNReal w < 0} from
          ⟨ENNReal.coe_ne_top,by simpa using hh⟩)
        exact hw.not_ge h
      simp [Z,levyDensity,τ,hw,Real.coe_toNNReal _ hn]
    · simp [Z,levyDensity,τ,hw]
  simpa only [he] using H
