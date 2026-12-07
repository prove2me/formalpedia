-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.alive_mass_gap_from_early_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:39:59.361327+00:00
-- url     : https://prove2.me/submissions/7f480e24-d167-4ec0-97d4-675519d49d40

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_8d.hex_ad.Thm_Kyprianou_Ch10_Bridges_actualClockSurvivalProbabilityPositive
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_f3.hex_26.Thm_Kyprianou_Ch10_Bridges_exponential_clock_survival_equals_one_minus_passage_laplace
import Theorems.hex_f9.hex_51.Thm_Kyprianou_Ch10_Bridges_same_law_first_strict_negative_laplace
import Theorems.hex_f1.hex_02.Thm_Kyprianou_Ch10_Bridges_early_exponential_survival_is_capped_clock_deficit
import Theorems.hex_bf.hex_43.Thm_Kyprianou_Ch10_Bridges_positive_capped_passage_mean
import Theorems.hex_ae.hex_ce.Thm_Kyprianou_Ch10_Bridges_early_clock_loss_ratio_limit
import Theorems.hex_e1.hex_0d.Thm_Kyprianou_Ch10_Bridges_normalized_clock_deficit
import Theorems.hex_9e.hex_b2.Thm_Kyprianou_Ch10_Bridges_finite_clock_deficit_as_real_integral
import Theorems.hex_7e.hex_ab.Thm_Kyprianou_Ch10_Grey_non_supercritical_right_inverse_tends_to_zero
import Theorems.hex_b8.hex_35.Thm_Kyprianou_Ch10_Grey_positive_right_inverse_has_finite_positive_root

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDConditioning (expClockProduct clockObservation clockSurvival conditional survivalRatio)
open Kyprianou.Ch10.Bridges

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hn : ¬ SupercriticalMechanism (Mechanism.psi T)) (x t : Time) (hx : 0 < x) (ht : 0 < t)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : Tendsto (fun θ : Time => Mechanism.psi T θ / (θ : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds ρ)) (a : Mass)
    (ha : Tendsto (fun q => survivalRatio X x t q univ)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds a)) :
    a ≤ 1 ∧ (a = 1 ↔ ρ = 0) := by
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability _
  let τ := Levy.firstStrictNegative X.path
  let Φ := fun q : Time => (Progeny.rightInverse (Mechanism.psi T) q).toNNReal
  let Z := fun w => (min (t : Mass) (τ w)).toNNReal
  let l := nhdsWithin (0 : Time) (Ioi 0)
  have hτ : Measurable τ := actualFirstStrictNegativeMeasurable X hX
  have hPosDen := actualClockSurvivalProbabilityPositive X hX x 1 hx zero_lt_one
  obtain ⟨hZ,hIZ,hZpos⟩ := positive_capped_passage_mean P τ hτ 1 t zero_lt_one ht hPosDen
  have hRoot (q : Time) (hq : 0 < q) : 0 < Φ q ∧ Mechanism.psi T (Φ q) = (q : ℝ) := by
    obtain ⟨r,hr,hrq,hq'⟩ := Kyprianou.Ch10.Grey.positive_right_inverse_has_finite_positive_root T hk hg q hq
    simpa only [Φ,hq',ENNReal.toNNReal_coe] using And.intro hr hrq
  have hΦ : Tendsto Φ l l := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [Φ,Function.comp_def,ENNReal.toNNReal_zero] using
        (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp
          (Kyprianou.Ch10.Grey.non_supercritical_right_inverse_tends_to_zero T hk hg hn)
    · exact eventually_nhdsWithin_of_forall (fun _ hq => (hRoot _ hq).1)
  have hrate : Tendsto (fun q : Time => (q : ℝ) / (Φ q : ℝ)) l (nhds ρ) := by
    apply (hρ.comp hΦ).congr'
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)] with q hq
    change Mechanism.psi T (Φ q) / (Φ q : ℝ) = (q : ℝ) / (Φ q : ℝ)
    rw [(hRoot q hq).2]
  let b := (∫ w, (Z w : ℝ) ∂P) / (x : ℝ) * ρ
  have hlim := early_clock_loss_ratio_limit P Z hZ hIZ x hx Φ hΦ ρ hrate
  have hloss : Tendsto (fun q => 1 - survivalRatio X x t q univ) l (nhds (ENNReal.ofReal b)) := by
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).congr'
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)] with q hq
    let d := 1 - Real.exp (-((Φ q : ℝ) * (x : ℝ)))
    have hd : 0 < d := by
      apply sub_pos.mpr
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
        (mul_pos (by exact_mod_cast (hRoot q hq).1) (by exact_mod_cast hx)))
    let S := {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1}
    let E := {p : Ω × ℝ | (t : ℝ) < p.2 ∧ (Real.toNNReal p.2 : Mass) < τ p.1}
    let ν := expClockProduct P q
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    letI : IsProbabilityMeasure (expMeasure (q : ℝ)) := isProbabilityMeasure_expMeasure hqR
    haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (P.prod (expMeasure (q : ℝ))))
    have hDen : ν S = ENNReal.ofReal d := by
      dsimp [ν,S,d]
      rw [exponential_clock_survival_equals_one_minus_passage_laplace P τ hτ q hq,
        same_law_first_strict_negative_laplace X T hX hL hk hg x q hq]
      simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal,Φ]
      rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le,ENNReal.ofReal_one]
    have hCap (w : Ω) : (Z w : Mass) = min (t : Mass) (τ w) := by
      exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
    have hE : clockObservation t univ ∩ clockSurvival X = E := by
      ext p
      simp [E,τ,clockObservation,clockSurvival]
    have hS : clockSurvival X = S := rfl
    have hCapped : ν S - ν E = ∫⁻ w, 1 - expNegMass q (Z w : Mass) ∂P := by
      have hEarly := early_exponential_survival_is_capped_clock_deficit P τ hτ q t hq ht
      change ν S - ν E = _ at hEarly
      simp_rw [← hCap] at hEarly
      rw [hEarly,finite_clock_deficit_as_real_integral P Z hZ q]
      have hOne := normalized_clock_deficit P Z hZ q 1 zero_lt_one
      dsimp only at hOne
      simp only [div_one,ENNReal.ofReal_one] at hOne
      exact hOne.2.symm.trans hOne.1
    have hFold := normalized_clock_deficit P Z hZ q d hd
    change ENNReal.ofReal ((∫ w, 1 - Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂P) / d) =
      1 - survivalRatio X x t q univ
    rw [← integral_div, ← hFold.2,hFold.1,← hCapped,← hDen,ENNReal.sub_div (fun _ _ => by rw [hDen]; exact
      (ENNReal.ofReal_pos.mpr hd).ne'),ENNReal.div_self (by rw [hDen]; exact (ENNReal.ofReal_pos.mpr hd).ne')
      (measure_ne_top ν S)]
    unfold survivalRatio conditional
    rw [hE,hS]
  have hlim' := (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp ha
  have hgap : 1 - a = ENNReal.ofReal b := tendsto_nhds_unique hlim' hloss
  have hale : a ≤ 1 := le_of_tendsto ha (Eventually.of_forall fun q => by
    unfold survivalRatio conditional
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right))
  refine ⟨hale,?_⟩
  constructor
  · intro he
    rw [he,tsub_self] at hgap
    have H := ENNReal.ofReal_eq_zero.mp hgap.symm
    have hW : 0 < (∫ w, (Z w : ℝ) ∂P) / (x : ℝ) := div_pos hZpos (by exact_mod_cast hx)
    by_contra hz
    exact (not_lt_of_ge H) (mul_pos hW (lt_of_le_of_ne hρ0 (Ne.symm hz)))
  · intro h
    have H : ENNReal.ofReal b = 0 := by simp [b,h]
    rw [H] at hgap
    exact hale.antisymm (tsub_eq_zero_iff_le.mp hgap)
