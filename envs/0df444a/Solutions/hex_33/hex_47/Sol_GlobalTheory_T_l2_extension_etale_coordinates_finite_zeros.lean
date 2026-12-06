-- Prove2me | solution 1 for GlobalTheory.T.l2_extension_etale_coordinates_finite_zeros
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:08:22.158943+00:00
-- url     : https://prove2.me/submissions/2011e365-fcd6-434c-9f0f-3689c43e194e

import Mathlib
import Definitions.hex_85.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ExtensionEtaleCoordinatesFiniteZeros
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_f2.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ExtensionEtaleCoordinatesFiniteZerosStatement
import Theorems.hex_f8.hex_d7.Thm_GlobalTheory_LogGrowth_ckR_two_of_smoothR
import Theorems.hex_6f.hex_f6.Thm_GlobalTheory_LogGrowth_levi_add_const
import Theorems.hex_3a.hex_40.Thm_GlobalTheory_LogGrowth_levi_const_fun
import Theorems.hex_b8.hex_3d.Thm_GlobalTheory_LogGrowth_smoothR_const
import Theorems.hex_13.hex_30.Thm_GlobalTheory_OTY_TwEst_extendByZeroOnSubset_apply_coe
import Theorems.hex_56.hex_0a.Thm_GlobalTheory_OTY_TwEst_nz_facts
import Theorems.hex_b3.hex_c9.Thm_GlobalTheory_T_cutoff_holo_smooth_dbar_formula
import Theorems.hex_6d.hex_57.Thm_GlobalTheory_T_etale_holomorphic_iff_chart_holomorphic
import Theorems.hex_e5.hex_69.Thm_GlobalTheory_T_exists_holo_l2_bound_of_increasing_weights
import Theorems.hex_0f.hex_2c.Thm_GlobalTheory_T_exists_local_holomorphic_extension_near_zeros
import Theorems.hex_58.hex_d3.Thm_GlobalTheory_T_exists_smoothCutoff_slope_three_quarters
import Theorems.hex_05.hex_1d.Thm_GlobalTheory_T_extension_across_hypersurface_values_at_zeros
import Theorems.hex_8a.hex_42.Thm_GlobalTheory_T_frameWeight_singularWeight_smooth_leviNonneg
import Theorems.hex_3d.hex_23.Thm_GlobalTheory_T_isSection_holomorphic_mul_frame_extendByZero
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_T_lintegral_sublevel_tail_le_of_finite
import Theorems.hex_39.hex_30.Thm_GlobalTheory_T_lintegral_weightedAtlas_frame_etale_transfer
import Theorems.hex_69.hex_2c.Thm_GlobalTheory_T_measurable_nsq_and_psi_of_isSecOn
import Theorems.hex_21.hex_6f.Thm_GlobalTheory_T_measure_compl_nonvanishingSet_eq_zero_of_dense
import Theorems.hex_a2.hex_17.Thm_GlobalTheory_T_nonvanishingSet_etale_stein
import Theorems.hex_71.hex_9c.Thm_GlobalTheory_T_sectionQuotient_holomorphic_measurable
import Theorems.hex_2b.hex_50.Thm_GlobalTheory_T_twistedEstimate_lhs_transfer
import Theorems.hex_0a.hex_bd.Thm_GlobalTheory_T_twistedEstimate_rhs_le_manifold
import Theorems.hex_96.hex_39.Thm_GlobalTheory_T_twistedExtension_etaleStein_sqIntegrable
import Theorems.hex_c3.hex_c9.Thm_GlobalTheory_T_weighted_l2_estimate_twisted_sections
import Theorems.hex_b2.hex_72.Thm_GlobalTheory_final_pointwise_le
import Theorems.hex_9d.hex_1f.Thm_GlobalTheory_weight_ge_of_nonpos
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_24.hex_65.Thm_ReciprocityTheory_L2DbarEstimates_levi_add
import Theorems.hex_73.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_levi_const_mul
import Theorems.hex_fe.hex_b7.Thm_ReciprocityTheory_L2DbarEstimates_lse
import Theorems.hex_39.hex_db.Thm_ReciprocityTheory_L2DbarEstimates_lse_smoothR_iff_real
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
namespace GlobalTheory.LogGrowth
noncomputable section
theorem logShift_lse {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (X : EtaleStein n M) (k : ℕ) :
    SmoothR n X.z (fun x => Real.log (1 + Real.exp (X.e x) / ((k : ℝ) + 1))) ∧
      LeviNonneg n X.z (fun x => Real.log (1 + Real.exp (X.e x) / ((k : ℝ) + 1))) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : SmoothR n X.z (fun y => X.e y + (-Real.log ((k : ℝ) + 1))) := by
    rw [lse_smoothR_iff_real]
    intro e he
    exact ((lse_smoothR_iff_real n X.z X.e).1 X.smooth_e e he).add contDiffOn_const
  have h := lse n M X.z X.isLocalHomeomorph 2 0
    ![fun _ => 0, fun y => X.e y + (-Real.log ((k : ℝ) + 1))] (fun j => j.elim0) ?_ ?_
    (fun j => j.elim0) ?_
  · have hfun : (fun x => Real.log (∑ i, Real.exp ((![fun _ => (0 : ℝ), fun y => X.e y + (-Real.log ((k : ℝ) + 1))] : Fin 2 → M → ℝ) i x) +
        ∑ j : Fin 0, ‖(j.elim0 : M → ℂ) x‖ ^ 2)) =
        fun x => Real.log (1 + Real.exp (X.e x) / ((k : ℝ) + 1)) := by
      funext x
      simp [Fin.sum_univ_two, Real.exp_add, Real.exp_neg, Real.exp_log hk, div_eq_mul_inv]
    rw [hfun] at h
    exact h
  · intro i
    fin_cases i
    · exact smoothR_const n X.z 0
    · exact hsub
  · intro i
    fin_cases i
    · intro x ξ
      simp [levi_const_fun]
    · intro x ξ
      show 0 ≤ (Levi n X.z (fun y => X.e y + (-Real.log ((k : ℝ) + 1))) x ξ).re
      rw [levi_add_const n X.z X.e _ X.smooth_e]
      exact X.levi_e x ξ
  · intro x
    simp
    positivity
end
end GlobalTheory.LogGrowth
end
section
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
namespace GlobalTheory.LogGrowth
noncomputable section
theorem twisted_extension_logGrowth : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M], ∀ (X : EtaleStein n M) (φ ψ : M → ℝ) (G : M → ℂ) (Ω : Set M) (δ T : ℝ) (θ : ℝ → ℝ), SmoothR n X.z φ → SmoothR n X.z ψ → (∀ x, ψ x ≤ 0) → 0 < δ → 300 ≤ T → IsCut T θ → (∀ α ∈ Set.Icc (1 : ℝ) (1 + δ), LeviNonneg n X.z (fun x => φ x + α * ψ x)) → IsOpen Ω → Measurable G → (∀ e : OpenPartialHomeomorph M (V n), IsChart n X.z e → DifferentiableOn ℂ (G ∘ e.symm) (e.target ∩ e.symm ⁻¹' Ω)) → (∀ x, δ * ψ x ≤ -T + 1 → x ∈ Ω) → (∃ (N : ℕ) (C : ℝ), ∀ x, -ψ x ≤ N * X.e x + C) → wint n X.z (fun x => (θ (δ * ψ x) : ℂ) * G x) φ < ⊤ → ∃ F : M → ℂ, Holo n X.z F ∧ ∫⁻ x, ENNReal.ofReal (‖(θ (δ * ψ x) : ℂ) * G x - F x‖ ^ 2 * (wT T (δ * ψ x) * Real.exp (-(φ x + ψ x)))) ∂vol n X.z ≤ 30 * ∫⁻ x in {x | -T - 1 ≤ δ * ψ x ∧ δ * ψ x ≤ -T + 1}, ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-(φ x + ψ x))) ∂vol n X.z := by
  intro n M _ _ _ _ _ X φ ψ G Ω δ T θ hφ hψ hψ0 hδ hT hθ hlevi hΩ hG hGhol hΩψ hgrow hfin
  obtain ⟨N, C, hNC⟩ := hgrow
  set B : ℝ≥0∞ := 30 * ∫⁻ x in {x | -T - 1 ≤ δ * ψ x ∧ δ * ψ x ≤ -T + 1},
    ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-(φ x + ψ x))) ∂vol n X.z with hB
  by_cases hBtop : B = ⊤
  · refine ⟨fun _ => 0, fun e _ => differentiableOn_const 0, ?_⟩
    rw [hBtop]
    exact le_top
  have hBlt : B < ⊤ := lt_top_iff_ne_top.2 hBtop
  set Lk : ℕ → M → ℝ := fun k x => Real.log (1 + Real.exp (X.e x) / ((k : ℝ) + 1)) with hLk
  have hL : ∀ k, SmoothR n X.z (Lk k) ∧ LeviNonneg n X.z (Lk k) := fun k => logShift_lse X k
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : ∀ k x, 0 ≤ Lk k x := by
    intro k x
    apply Real.log_nonneg
    have : 0 ≤ Real.exp (X.e x) / ((k : ℝ) + 1) := by positivity
    linarith
  have hLlow : ∀ (k : ℕ) (x : M), X.e x - Real.log ((k : ℝ) + 1) ≤ Lk k x := by
    intro k x
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ha : 0 < Real.exp (X.e x) / ((k : ℝ) + 1) := by positivity
    calc X.e x - Real.log ((k : ℝ) + 1) = Real.log (Real.exp (X.e x) / ((k : ℝ) + 1)) := by
          rw [Real.log_div (Real.exp_pos _).ne' hk.ne', Real.log_exp]
      _ ≤ Lk k x := Real.log_le_log ha (by linarith)
  have hφR := (lse_smoothR_iff_real n X.z φ).1 hφ
  have hψR := (lse_smoothR_iff_real n X.z ψ).1 hψ
  have hsmk : ∀ k, SmoothR n X.z (fun x => φ x + N * Lk k x) := by
    intro k
    rw [lse_smoothR_iff_real]
    intro e he
    exact (hφR e he).add (contDiffOn_const.mul ((lse_smoothR_iff_real n X.z _).1 (hL k).1 e he))
  have hpk : ∀ k, SmoothR n X.z (fun x => (φ x + N * Lk k x) + ψ x) := by
    intro k
    rw [lse_smoothR_iff_real]
    intro e he
    exact ((lse_smoothR_iff_real n X.z _).1 (hsmk k) e he).add (hψR e he)
  have hstep : ∀ k : ℕ, ∃ F : M → ℂ, Holo n X.z F ∧
      ∫⁻ x, ENNReal.ofReal (‖(θ (δ * ψ x) : ℂ) * G x - F x‖ ^ 2 *
        (wT T (δ * ψ x) * Real.exp (-((φ x + N * Lk k x) + ψ x)))) ∂vol n X.z ≤ B := by
    intro k
    have hlev : ∀ α ∈ Set.Icc (1 : ℝ) (1 + δ),
        LeviNonneg n X.z (fun x => (φ x + N * Lk k x) + α * ψ x) := by
      intro α hα x ξ
      have hfun : (fun x => (φ x + N * Lk k x) + α * ψ x) =
          fun y => (fun x => φ x + α * ψ x) y + (fun x => (N : ℝ) * Lk k x) y := by
        funext y; ring
      have hc1 : SmoothR n X.z (fun x => φ x + α * ψ x) := by
        rw [lse_smoothR_iff_real]
        intro e he
        exact (hφR e he).add (contDiffOn_const.mul (hψR e he))
      rw [hfun, levi_add n X.z (fun x => φ x + α * ψ x) (fun x => (N : ℝ) * Lk k x)
        (ckR_two_of_smoothR n X.z _ hc1)
        (ckR_two_of_smoothR n X.z _ (by
          rw [lse_smoothR_iff_real]
          intro e he
          exact contDiffOn_const.mul ((lse_smoothR_iff_real n X.z _).1 (hL k).1 e he))),
        levi_const_mul n X.z (N : ℝ) (Lk k) (ckR_two_of_smoothR n X.z _ (hL k).1)]
      rw [Complex.add_re, Complex.re_ofReal_mul]
      exact add_nonneg (hlevi α hα x ξ) (mul_nonneg hN0 ((hL k).2 x ξ))
    have hfin' : wint n X.z (fun x => (θ (δ * ψ x) : ℂ) * G x)
        (fun x => (φ x + N * Lk k x) + ψ x) < ⊤ := by
      unfold wint at hfin ⊢
      have hK : ∀ x, ENNReal.ofReal (‖(θ (δ * ψ x) : ℂ) * G x‖ ^ 2 *
          Real.exp (-((φ x + N * Lk k x) + ψ x))) ≤
          ENNReal.ofReal (Real.exp (C + N * Real.log ((k : ℝ) + 1))) *
            ENNReal.ofReal (‖(θ (δ * ψ x) : ℂ) * G x‖ ^ 2 * Real.exp (-φ x)) := by
        intro x
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        have h2 : (N : ℝ) * X.e x - N * Real.log ((k : ℝ) + 1) ≤ N * Lk k x := by
          have := mul_le_mul_of_nonneg_left (hLlow k x) hN0
          linarith [mul_sub (N : ℝ) (X.e x) (Real.log ((k : ℝ) + 1))]
        have h3 : Real.exp (-((φ x + N * Lk k x) + ψ x)) ≤
            Real.exp (C + N * Real.log ((k : ℝ) + 1)) * Real.exp (-φ x) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          linarith [hNC x]
        calc ‖(θ (δ * ψ x) : ℂ) * G x‖ ^ 2 * Real.exp (-((φ x + N * Lk k x) + ψ x))
            ≤ ‖(θ (δ * ψ x) : ℂ) * G x‖ ^ 2 *
              (Real.exp (C + N * Real.log ((k : ℝ) + 1)) * Real.exp (-φ x)) :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = _ := by ring
      calc _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (C + N * Real.log ((k : ℝ) + 1))) *
            ENNReal.ofReal (‖(θ (δ * ψ x) : ℂ) * G x‖ ^ 2 * Real.exp (-φ x)) ∂vol n X.z :=
            lintegral_mono hK
        _ = ENNReal.ofReal (Real.exp (C + N * Real.log ((k : ℝ) + 1))) *
            ∫⁻ x, ENNReal.ofReal (‖(θ (δ * ψ x) : ℂ) * G x‖ ^ 2 * Real.exp (-φ x)) ∂vol n X.z :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    obtain ⟨F, hF, hFle⟩ := GlobalTheory.T.twistedExtension_etaleStein_sqIntegrable n M X (fun x => φ x + N * Lk k x) ψ G Ω δ T θ (hsmk k)
      hψ hψ0 hδ hT hθ hlev hΩ hG hGhol hΩψ hfin'
    refine ⟨F, hF, hFle.trans ?_⟩
    rw [hB]
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun x => ?_) (zero_le)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.2
    have := mul_nonneg hN0 (hL0 k x)
    linarith
  choose F hFholo hFle using hstep
  have hz := X.isLocalHomeomorph
  have hψc : Continuous ψ := by
    have h := Smooth.continuous n X.z hz _ hψ
    simpa [Function.comp_def] using Complex.continuous_re.comp h
  have hF0 := (GlobalTheory.T.cutoff_holo_smooth_dbar_formula n M X ψ G Ω δ (-T + 1) θ hψ hθ.1 hθ.2.2.1 hΩ hGhol hΩψ).1
  have hF0c := Smooth.continuous n X.z hz _ hF0
  have hden : ∀ x, 0 < 1 + min ((δ * ψ x) ^ 2) ((T + 1) ^ 2) := fun x =>
    add_pos_of_pos_of_nonneg one_pos (le_min (sq_nonneg _) (sq_nonneg _))
  have homc : Continuous (fun x => wT T (δ * ψ x)) := by
    unfold wT
    exact Continuous.div continuous_const (continuous_const.add
      (((continuous_const.mul hψc).pow 2).min continuous_const)) fun x => (hden x).ne'
  have hc : (0 : ℝ) < 1 / (1 + (T + 1) ^ 2) := by positivity
  have hbd : ∀ x, 1 / (1 + (T + 1) ^ 2) ≤ wT T (δ * ψ x) ∧ wT T (δ * ψ x) ≤ 1 := by
    intro x
    unfold wT
    constructor
    · exact one_div_le_one_div_of_le (hden x) (by linarith [min_le_right ((δ * ψ x) ^ 2) ((T + 1) ^ 2)])
    · rw [div_le_one (hden x)]
      linarith [le_min (sq_nonneg (δ * ψ x)) (sq_nonneg (T + 1))]
  have hanti : ∀ x, Antitone (fun k => (φ x + N * Lk k x) + ψ x) := by
    intro x k k' hkk
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkk' : (k : ℝ) + 1 ≤ (k' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkk 1
    have h1 : Lk k' x ≤ Lk k x := by
      apply Real.log_le_log (by have : 0 ≤ Real.exp (X.e x) / ((k' : ℝ) + 1) := by positivity
                                linarith)
      have := div_le_div_of_nonneg_left (Real.exp_pos (X.e x)).le hk hkk'
      linarith
    have := mul_le_mul_of_nonneg_left h1 hN0
    show (φ x + N * Lk k' x) + ψ x ≤ (φ x + N * Lk k x) + ψ x
    linarith
  have htend : ∀ x, Tendsto (fun k => (φ x + N * Lk k x) + ψ x) atTop (𝓝 (φ x + ψ x)) := by
    intro x
    have h1 : Tendsto (fun k : ℕ => Real.exp (X.e x) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have h2 := (tendsto_const_div_atTop_nhds_zero_nat (Real.exp (X.e x))).comp
        (tendsto_add_atTop_nat 1)
      refine h2.congr fun k => ?_
      simp [Function.comp]
    have h3 : Tendsto (fun k : ℕ => Lk k x) atTop (𝓝 (Real.log (1 + 0))) :=
      ((Real.continuousAt_log (by norm_num)).tendsto).comp (tendsto_const_nhds.add h1)
    rw [add_zero, Real.log_one] at h3
    have h4 := ((tendsto_const_nhds (x := φ x)).add (h3.const_mul (N : ℝ))).add_const (ψ x)
    simpa using h4
  obtain ⟨Gf, hGf, hGle⟩ := GlobalTheory.T.exists_holo_l2_bound_of_increasing_weights n M X (fun x => (θ (δ * ψ x) : ℂ) * G x)
    (fun x => wT T (δ * ψ x)) (1 / (1 + (T + 1) ^ 2)) (fun k x => (φ x + N * Lk k x) + ψ x)
    (fun x => φ x + ψ x) F B hF0c homc hc hbd hpk hanti htend hFholo hBlt hFle
  exact ⟨Gf, hGf, hGle⟩
end
end GlobalTheory.LogGrowth
end
section
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.twisted_extension_etaleStein_logGrowthWeight : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M], ∀ (X : EtaleStein n M) (φ ψ : M → ℝ) (G : M → ℂ) (Ω : Set M) (δ T : ℝ) (θ : ℝ → ℝ), SmoothR n X.z φ → SmoothR n X.z ψ → (∀ x, ψ x ≤ 0) → 0 < δ → 300 ≤ T → IsCut T θ → (∀ α ∈ Set.Icc (1 : ℝ) (1 + δ), LeviNonneg n X.z (fun x => φ x + α * ψ x)) → IsOpen Ω → Measurable G → (∀ e : OpenPartialHomeomorph M (V n), IsChart n X.z e → DifferentiableOn ℂ (G ∘ e.symm) (e.target ∩ e.symm ⁻¹' Ω)) → (∀ x, δ * ψ x ≤ -T + 1 → x ∈ Ω) → (∃ (N : ℕ) (C : ℝ), ∀ x, -ψ x ≤ N * X.e x + C) → wint n X.z (fun x => (θ (δ * ψ x) : ℂ) * G x) φ < ⊤ → ∃ F : M → ℂ, Holo n X.z F ∧ ∫⁻ x, ENNReal.ofReal (‖(θ (δ * ψ x) : ℂ) * G x - F x‖ ^ 2 * (wT T (δ * ψ x) * Real.exp (-(φ x + ψ x)))) ∂vol n X.z ≤ 30 * ∫⁻ x in {x | -T - 1 ≤ δ * ψ x ∧ δ * ψ x ≤ -T + 1}, ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-(φ x + ψ x))) ∂vol n X.z := by
  first | exact @GlobalTheory.LogGrowth.twisted_extension_logGrowth | exact GlobalTheory.LogGrowth.twisted_extension_logGrowth | (intros; apply GlobalTheory.LogGrowth.twisted_extension_logGrowth <;> assumption)
end
section
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
theorem GlobalTheory.OTY.TwEst.twisted_estimate_nz : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (E L : La) (s : Fin n → ι → Y → ℂ), (∀ k, A.IsSec L (s k)) → (∀ y, A.sqn L s y ≤ 1) → ∀ δ : ℝ, 0 < δ → (∀ α ∈ Set.Icc (1 : ℝ) (1 + δ), ∀ i y, y ∈ (A.chart i).source → y ∉ A.zeroSet s → ∀ ξ : Fin n → ℂ, 0 ≤ A.leviAt i (fun x => A.ph E i x + α * psi A L s x) y ξ) → ∀ (Λ : La) (τ : ι → Y → ℂ) (z : Y → V n) (β : ι → Y → ℂ), (A.IsSec Λ τ ∧ A.Pos Λ (fun _ => 0) ∧ Etale A (nz A τ) z ∧ A.IsFrameOn (A.kap + E) (nz A τ) β ∧ Dense (nz A τ) ∧ ∃ C : ℝ, 0 < C ∧ ∀ y, A.nsq Λ τ y ≤ C * A.sqn L s y) → ∀ (Ω : Set Y) (h : ι → Y → ℂ) (T : ℝ) (θ : ℝ → ℝ), (IsOpen Ω ∧ A.IsSecOn (A.kap + E) Ω h ∧ (∀ i y, y ∉ Ω → h i y = 0)) → 300 ≤ T → IsCut T θ → (∀ y, y ∉ A.zeroSet s → δ * psi A L s y ≤ -T + 1 → y ∈ Ω) → ∫⁻ y, ENNReal.ofReal (A.nsq (A.kap + E) h y) ∂A.mu < ⊤ → ∃ F : ι → Y → ℂ, A.IsSecOn (A.kap + E) (nz A τ) F ∧ ∫⁻ y in nz A τ, ENNReal.ofReal (A.nsq (A.kap + E) (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y * (wT T (δ * psi A L s y) * Real.exp (-psi A L s y))) ∂A.mu ≤ 30 * ∫⁻ y in {y | -T - 1 ≤ δ * psi A L s y ∧ δ * psi A L s y ≤ -T + 1}, ENNReal.ofReal (A.nsq (A.kap + E) h y * Real.exp (-psi A L s y)) ∂A.mu := by
  intro n Y _ _ _ _ _ _ ι La _ A E L s hs hsq δ hδ hlev Λ τ z β hdat Ω h T θ hhd hT hθ hΩcov hfin
  obtain ⟨hτ, hpos, hz, hβ, _hdense, C, hC0, hC⟩ := hdat
  obtain ⟨hΩ, hh, hh0⟩ := hhd
  obtain ⟨X, hXz, hXe⟩ := GlobalTheory.T.nonvanishingSet_etale_stein n Y ι La A Λ τ z hτ hpos hz
  have hU : IsOpen (nz A τ) := hz.isOpen
  have hpt := GlobalTheory.OTY.TwEst.nz_facts A L Λ s τ C hC0 hsq hC
  obtain ⟨hsmφ, hsmψ, hlevi⟩ := GlobalTheory.T.frameWeight_singularWeight_smooth_leviNonneg n Y ι La A E L s hs δ hlev (nz A τ) z β hz hβ
    (fun y hy => (hpt y hy).1)
  obtain ⟨hqd, hqm, hq⟩ := GlobalTheory.T.sectionQuotient_holomorphic_measurable n Y ι La A (A.kap + E) (nz A τ) Ω β h hU hΩ hβ hh hh0
  have hψm : Measurable (psi A L s) :=
    (GlobalTheory.T.measurable_nsq_and_psi_of_isSecOn n Y ι La A (A.kap + E) Ω h hΩ hh hh0).2 L s hs
  have htr := GlobalTheory.T.lintegral_weightedAtlas_frame_etale_transfer n Y ι La A E (nz A τ) z β hz hβ
  have hGholo : ∀ e : OpenPartialHomeomorph (nz A τ) (V n), IsChart n X.z e →
      DifferentiableOn ℂ ((fun y : nz A τ => GlobalTheory.OTY.TwEst.quot A h β y) ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' Ω)) := by
    rw [hXz]
    exact (GlobalTheory.T.etale_holomorphic_iff_chart_holomorphic n Y ι La A (nz A τ) z hz Ω (GlobalTheory.OTY.TwEst.quot A h β) hΩ).2 hqd
  have hGm : Measurable (fun y : nz A τ => GlobalTheory.OTY.TwEst.quot A h β y) := by
    have h1 := hqm.comp (measurable_subtype_coe : Measurable (Subtype.val : nz A τ → Y))
    convert h1 using 1
    funext y
    simp only [Function.comp, GlobalTheory.OTY.TwEst.extendByZeroOnSubset_apply_coe]
  have hθc : Continuous θ := hθ.1.continuous
  have hθb : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := hθ.2.2.2.1
  have hwint := GlobalTheory.T.weighted_l2_estimate_twisted_sections n Y ι La A E L s (nz A τ) z β h hU htr hq hqm hψm δ θ hθc hθb
  obtain ⟨F0, hF0, hest⟩ := GlobalTheory.T.twisted_extension_etaleStein_logGrowthWeight n (nz A τ) X
    (fun y => GlobalTheory.OTY.TwEst.wt A E β z y) (fun y => psi A L s y)
    (fun y => GlobalTheory.OTY.TwEst.quot A h β y) (Subtype.val ⁻¹' Ω) δ T θ
    (by rw [hXz]; exact hsmφ) (by rw [hXz]; exact hsmψ) (fun x => (hpt x x.2).2.1) hδ hT hθ
    (by rw [hXz]; exact hlevi) (hΩ.preimage continuous_subtype_val) hGm hGholo
    (fun x hx => hΩcov x (hpt x x.2).1 hx)
    ⟨n, n * Real.log C, fun x => by rw [hXe]; exact (hpt x x.2).2.2⟩
    (by rw [hXz]; exact lt_of_le_of_lt hwint hfin)
  rw [hXz] at hF0 hest
  obtain ⟨hFsec, hFm⟩ := GlobalTheory.T.isSection_holomorphic_mul_frame_extendByZero n Y ι La A (A.kap + E) (nz A τ) z β F0 hz hβ hF0
  refine ⟨fun i y => β i y * GlobalTheory.OTY.TwEst.ext0 (nz A τ) F0 y, hFsec, ?_⟩
  exact (GlobalTheory.T.twistedEstimate_lhs_transfer n Y ι La A E L s (nz A τ) z β h hU htr hq hqm hψm δ T θ F0 hθc hFm).trans_le
    (hest.trans (mul_le_mul_of_nonneg_left
      (GlobalTheory.T.twistedEstimate_rhs_le_manifold n Y ι La A E L s (nz A τ) z β h hU htr hq hqm hψm δ T) (by norm_num)))
end
section
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.twistedEstimate_etalePart_manifold : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (E L : La) (s : Fin n → ι → Y → ℂ), (∀ k, A.IsSec L (s k)) → (∀ y, A.sqn L s y ≤ 1) → ∀ δ : ℝ, 0 < δ → (∀ α ∈ Set.Icc (1 : ℝ) (1 + δ), ∀ i y, y ∈ (A.chart i).source → y ∉ A.zeroSet s → ∀ ξ : Fin n → ℂ, 0 ≤ A.leviAt i (fun x => A.ph E i x + α * psi A L s x) y ξ) → ∀ (Λ : La) (τ : ι → Y → ℂ) (z : Y → V n) (β : ι → Y → ℂ), (A.IsSec Λ τ ∧ A.Pos Λ (fun _ => 0) ∧ Etale A (nz A τ) z ∧ A.IsFrameOn (A.kap + E) (nz A τ) β ∧ Dense (nz A τ) ∧ ∃ C : ℝ, 0 < C ∧ ∀ y, A.nsq Λ τ y ≤ C * A.sqn L s y) → ∀ (Ω : Set Y) (h : ι → Y → ℂ) (T : ℝ) (θ : ℝ → ℝ), (IsOpen Ω ∧ A.IsSecOn (A.kap + E) Ω h ∧ (∀ i y, y ∉ Ω → h i y = 0)) → 300 ≤ T → IsCut T θ → (∀ y, y ∉ A.zeroSet s → δ * psi A L s y ≤ -T + 1 → y ∈ Ω) → ∫⁻ y, ENNReal.ofReal (A.nsq (A.kap + E) h y) ∂A.mu < ⊤ → ∃ F : ι → Y → ℂ, A.IsSecOn (A.kap + E) (nz A τ) F ∧ ∫⁻ y in nz A τ, ENNReal.ofReal (A.nsq (A.kap + E) (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y * (wT T (δ * psi A L s y) * Real.exp (-psi A L s y))) ∂A.mu ≤ 30 * ∫⁻ y in {y | -T - 1 ≤ δ * psi A L s y ∧ δ * psi A L s y ≤ -T + 1}, ENNReal.ofReal (A.nsq (A.kap + E) h y * Real.exp (-psi A L s y)) ∂A.mu := by
  first | exact @GlobalTheory.OTY.TwEst.twisted_estimate_nz | exact GlobalTheory.OTY.TwEst.twisted_estimate_nz | (intros; apply GlobalTheory.OTY.TwEst.twisted_estimate_nz <;> assumption)
end
section
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
namespace GlobalTheory
theorem l2_extension_of_etale_coordinates : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), 1 ≤ n → ∀ (E L : La) (s : Fin n → ι → Y → ℂ), (∀ k, A.IsSec L (s k)) → ∀ hS : (A.zeroSet s).Finite, (∀ P ∈ A.zeroSet s, jacAt A s P ≠ 0) → (∀ y, A.sqn L s y ≤ 1) → ∀ δ : ℝ, 0 < δ → (∀ α ∈ Set.Icc (1 : ℝ) (1 + δ), ∀ i y, y ∈ (A.chart i).source → y ∉ A.zeroSet s → ∀ ξ : Fin n → ℂ, 0 ≤ A.leviAt i (fun x => A.ph E i x + α * psi A L s x) y ξ) → ∀ (Λ : La) (τ : ι → Y → ℂ) (z : Y → V n) (β : ι → Y → ℂ), (A.IsSec Λ τ ∧ A.Pos Λ (fun _ => 0) ∧ Etale A (nz A τ) z ∧ A.IsFrameOn (A.kap + E) (nz A τ) β ∧ Dense (nz A τ) ∧ ∃ C : ℝ, 0 < C ∧ ∀ y, A.nsq Λ τ y ≤ C * A.sqn L s y) → ∀ f : Y → ℂ, ∃ F : ι → Y → ℂ, A.IsSec (A.kap + E) F ∧ (∀ P ∈ A.zeroSet s, F (A.pick P) P = f P) ∧ ∫⁻ y, ENNReal.ofReal (2 ^ n * (1 / (1 + (δ * psi A L s y) ^ 2) * A.nsq (A.kap + E) F y * Real.exp (-psi A L s y))) ∂A.mu ≤ ENNReal.ofReal (34 / δ * (resConst n * ∑ P ∈ hS.toFinset, resSq A E L s P (f P))) := by
  intro n Y _ _ _ _ _ _ ι La _ A hn E L s hs hS hjac hsq δ hδ hlevi Λ τ z β hΛ f
  obtain ⟨hτ, hpos, het, hfr, hdense, C, hC, hCb⟩ := hΛ
  have hres_nn : ∀ P, 0 ≤ resSq A E L s P (f P) := fun P => by
    unfold resSq; positivity
  have hSg_nn : 0 ≤ ∑ P ∈ hS.toFinset, resSq A E L s P (f P) :=
    Finset.sum_nonneg fun P _ => hres_nn P
  rcases hSg_nn.eq_or_lt with h0 | hSpos
  · refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
    · unfold WeightedAtlas.IsSec WeightedAtlas.IsSecOn
      exact ⟨fun i => differentiableOn_const 0, fun i j y _ _ _ => by simp⟩
    · intro P hP
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun P _ => hres_nn P)).1 h0.symm P
        (hS.mem_toFinset.2 hP)
      unfold resSq at hz
      have hexp := Real.exp_pos (-A.ph E (A.pick P) P + (n : ℝ) * A.ph L (A.pick P) P)
      have h1 : ‖f P / jacAt A s P‖ ^ 2 = 0 := by
        rcases mul_eq_zero.1 hz with h | h
        · exact h
        · exact absurd h hexp.ne'
      have h2 : f P / jacAt A s P = 0 := by simpa using h1
      rcases div_eq_zero_iff.1 h2 with h | h
      · simp [h]
      · exact absurd h (hjac P hP)
    · simp [WeightedAtlas.nsq]
  · have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    obtain ⟨Ω, h, m, ⟨hΩo, hhsec, hh0⟩, hm, hmΩ, hval, hshell, hfin⟩ :=
      GlobalTheory.T.exists_local_holomorphic_extension_near_zeros n Y ι La A hn E L s hs hS hjac f δ hδ
    obtain ⟨hNm, hψm⟩ := GlobalTheory.T.measurable_nsq_and_psi_of_isSecOn n Y ι La A (A.kap + E) Ω h hΩo hhsec hh0
    have hψm' := hψm L s hs
    have hN_nn : ∀ (la : La) (F : ι → Y → ℂ) y, 0 ≤ A.nsq la F y := fun la F y => by
      unfold WeightedAtlas.nsq; positivity
    have hsqn_nn : ∀ y, 0 ≤ A.sqn L s y := fun y =>
      Finset.sum_nonneg fun k _ => hN_nn L (s k) y
    have hψle : ∀ y, psi A L s y ≤ 0 := fun y => by
      unfold psi
      exact mul_nonpos_of_nonneg_of_nonpos hn0.le (Real.log_nonpos (hsqn_nn y) (hsq y))
    have hc0 : 0 < min 1 (1 / (2 * δ ^ 2)) := lt_min one_pos (by positivity)
    have hL2 : ∫⁻ y, ENNReal.ofReal (A.nsq (A.kap + E) h y) ∂A.mu < ⊤ := by
      have hle : ∀ y, ENNReal.ofReal (A.nsq (A.kap + E) h y) ≤
          ENNReal.ofReal (1 / min 1 (1 / (2 * δ ^ 2))) * ENNReal.ofReal (1 / (1 + (δ * psi A L s y) ^ 2) *
            A.nsq (A.kap + E) h y * Real.exp (-psi A L s y)) := by
        intro y
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hw := weight_ge_of_nonpos δ (psi A L s y) hδ (hψle y)
        have hN := hN_nn (A.kap + E) h y
        have key : min 1 (1 / (2 * δ ^ 2)) * A.nsq (A.kap + E) h y ≤
            1 / (1 + (δ * psi A L s y) ^ 2) * A.nsq (A.kap + E) h y * Real.exp (-psi A L s y) := by
          nlinarith [mul_le_mul_of_nonneg_right hw hN]
        calc A.nsq (A.kap + E) h y
            = 1 / min 1 (1 / (2 * δ ^ 2)) * (min 1 (1 / (2 * δ ^ 2)) * A.nsq (A.kap + E) h y) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
      calc _ ≤ ∫⁻ y, ENNReal.ofReal (1 / min 1 (1 / (2 * δ ^ 2))) *
            ENNReal.ofReal (1 / (1 + (δ * psi A L s y) ^ 2) * A.nsq (A.kap + E) h y *
              Real.exp (-psi A L s y)) ∂A.mu := lintegral_mono hle
        _ = ENNReal.ofReal (1 / min 1 (1 / (2 * δ ^ 2))) *
            ∫⁻ y, ENNReal.ofReal (1 / (1 + (δ * psi A L s y) ^ 2) * A.nsq (A.kap + E) h y *
              Real.exp (-psi A L s y)) ∂A.mu := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    set K : ℝ := Real.pi ^ n / ((n - 1).factorial : ℝ) / δ *
        ∑ P ∈ hS.toFinset, resSq A E L s P (f P) with hK
    have hKpos : 0 < K := by
      have := Real.pi_pos
      have : (0:ℝ) < ((n - 1).factorial : ℝ) := by positivity
      exact mul_pos (by positivity) hSpos
    have hggm : Measurable (fun y => ENNReal.ofReal (1 / (1 + (δ * psi A L s y) ^ 2) *
        A.nsq (A.kap + E) h y * Real.exp (-psi A L s y))) := by
      refine Measurable.ennreal_ofReal ?_
      exact ((measurable_const.div (measurable_const.add ((hψm'.const_mul δ).pow_const 2))).mul
        hNm).mul hψm'.neg.exp
    obtain ⟨T0, hT0⟩ := GlobalTheory.T.lintegral_sublevel_tail_le_of_finite Y A.mu
      (fun y => ENNReal.ofReal (1 / (1 + (δ * psi A L s y) ^ 2) *
        A.nsq (A.kap + E) h y * Real.exp (-psi A L s y)))
      (fun y => δ * psi A L s y) (hψm'.const_mul δ) hfin hggm
      (ENNReal.ofReal (K / 8)) (ENNReal.ofReal_pos.2 (by positivity))
    set T : ℝ := max 300 (max T0 (2 - δ * n * Real.log m)) with hT
    have hT300 : 300 ≤ T := le_max_left _ _
    have hTT0 : T0 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
    have hT1 : 2 - δ * n * Real.log m ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
    have hdeep : ∀ y, δ * psi A L s y ≤ -T + 1 → A.sqn L s y < m := by
      intro y hy
      rcases (hsqn_nn y).eq_or_lt with h0 | hp
      · rw [← h0]; exact hm
      · have hdn : 0 < δ * n := mul_pos hδ hn0
        have h1 : δ * n * Real.log (A.sqn L s y) < δ * n * Real.log m := by
          have : δ * psi A L s y = δ * n * Real.log (A.sqn L s y) := by unfold psi; ring
          linarith
        have h2 := lt_of_mul_lt_mul_left h1 hdn.le
        exact (Real.log_lt_log_iff hp hm).1 h2
    have hsubΩ : ∀ y, y ∉ A.zeroSet s → δ * psi A L s y ≤ -T + 1 → y ∈ Ω :=
      fun y _ hy => hmΩ y (hdeep y hy)
    have hzΩ : A.zeroSet s ⊆ Ω := by
      intro y hy
      have hy' : ∀ k, s k (A.pick y) y = 0 := hy
      apply hmΩ
      have : A.sqn L s y = 0 := by
        unfold WeightedAtlas.sqn
        apply Finset.sum_eq_zero
        intro k _
        unfold WeightedAtlas.nsq
        rw [hy' k]; simp
      rw [this]; exact hm
    obtain ⟨θ, hθ⟩ := GlobalTheory.T.exists_smoothCutoff_slope_three_quarters T
    obtain ⟨F, hFsec, hFbd⟩ := GlobalTheory.T.twistedEstimate_etalePart_manifold n Y ι La A E L s hs hsq δ hδ hlevi Λ τ z β
      ⟨hτ, hpos, het, hfr, hdense, C, hC, hCb⟩ Ω h T θ ⟨hΩo, hhsec, hh0⟩ hT300 hθ hsubΩ hL2
    have hshellT := hshell T (by linarith)
    have hFbd' : (∫⁻ y in nz A τ, ENNReal.ofReal (A.nsq (A.kap + E)
        (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y *
          (wT T (δ * psi A L s y) * Real.exp (-psi A L s y))) ∂A.mu) ≤ ENNReal.ofReal (62 * K) := by
      calc _ ≤ _ := hFbd
        _ ≤ 30 * ENNReal.ofReal (62 / 30 * (Real.pi ^ n / ((n - 1).factorial : ℝ)) / δ *
              ∑ P ∈ hS.toFinset, resSq A E L s P (f P)) := by gcongr
        _ = ENNReal.ofReal (62 * K) := by
          rw [show (30 : ℝ≥0∞) = ENNReal.ofReal 30 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; rw [hK]; ring
    obtain ⟨G, hGsec, hGF, hGP⟩ := GlobalTheory.T.extension_across_hypersurface_values_at_zeros n Y ι La A hn E L s hs hS hjac hsq δ hδ Λ τ hτ
      hdense Ω h T θ ⟨hΩo, hhsec, hh0⟩ hzΩ hθ hL2 F hFsec (lt_of_le_of_lt hFbd' ENNReal.ofReal_lt_top)
    refine ⟨G, hGsec, fun P hP => (hGP P hP).trans (hval P hP), ?_⟩
    have hnull : A.mu (nz A τ)ᶜ = 0 := GlobalTheory.T.measure_compl_nonvanishingSet_eq_zero_of_dense n Y ι La A Λ τ hτ hdense
    have hnzm : MeasurableSet (nz A τ) := het.isOpen.measurableSet
    have hSm : MeasurableSet {y | δ * psi A L s y ≤ -T + 1} :=
      measurableSet_le (hψm'.const_mul δ) measurable_const
    have hae : ∀ᵐ y ∂A.mu, y ∈ nz A τ := by
      rw [ae_iff]; exact hnull
    have hpt : ∀ᵐ y ∂A.mu, ENNReal.ofReal (2 ^ n * (1 / (1 + (δ * psi A L s y) ^ 2) *
        A.nsq (A.kap + E) G y * Real.exp (-psi A L s y))) ≤
        ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal (32 / 31) * (nz A τ).indicator (fun y =>
          ENNReal.ofReal (A.nsq (A.kap + E) (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y *
            (wT T (δ * psi A L s y) * Real.exp (-psi A L s y)))) y +
          ENNReal.ofReal 32 * {y | δ * psi A L s y ≤ -T + 1}.indicator (fun y =>
            ENNReal.ofReal (1 / (1 + (δ * psi A L s y) ^ 2) *
              A.nsq (A.kap + E) h y * Real.exp (-psi A L s y))) y) := by
      filter_upwards [hae] with y hy
      rw [Set.indicator_of_mem hy]
      have hGy : G (A.pick y) y = F (A.pick y) y := hGF (A.pick y) y hy (A.mem_pick y)
      have hθ01 := hθ.2.2.2.1 (δ * psi A L s y)
      have hind : ENNReal.ofReal (θ (δ * psi A L s y) ^ 2 * (1 / (1 + (δ * psi A L s y) ^ 2) *
          A.nsq (A.kap + E) h y * Real.exp (-psi A L s y))) ≤
          {y | δ * psi A L s y ≤ -T + 1}.indicator (fun y =>
            ENNReal.ofReal (1 / (1 + (δ * psi A L s y) ^ 2) *
              A.nsq (A.kap + E) h y * Real.exp (-psi A L s y))) y := by
        by_cases hyS : δ * psi A L s y ≤ -T + 1
        · rw [Set.indicator_of_mem (show y ∈ {y | δ * psi A L s y ≤ -T + 1} from hyS)]
          apply ENNReal.ofReal_le_ofReal
          have hX : 0 ≤ 1 / (1 + (δ * psi A L s y) ^ 2) * A.nsq (A.kap + E) h y *
              Real.exp (-psi A L s y) := by
            have := hN_nn (A.kap + E) h y
            positivity
          apply mul_le_of_le_one_left hX
          nlinarith [hθ01.1, hθ01.2]
        · have h0 : θ (δ * psi A L s y) = 0 := hθ.2.2.1 _ (le_of_lt (not_le.1 hyS))
          rw [h0]; simp
      have hreal := final_pointwise_le n (δ * psi A L s y) T (θ (δ * psi A L s y))
        (Real.exp (-A.ph (A.kap + E) (A.pick y) y)) (Real.exp (-psi A L s y))
        (F (A.pick y) y) (h (A.pick y) y) (Real.exp_pos _).le (Real.exp_pos _).le
      have hnG : A.nsq (A.kap + E) G y =
          ‖F (A.pick y) y‖ ^ 2 * Real.exp (-A.ph (A.kap + E) (A.pick y) y) := by
        simp only [WeightedAtlas.nsq, hGy]
      have ha0 : 0 ≤ A.nsq (A.kap + E) (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y *
          (wT T (δ * psi A L s y) * Real.exp (-psi A L s y)) := by
        have := hN_nn (A.kap + E) (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y
        have hw : 0 ≤ wT T (δ * psi A L s y) := by unfold wT; positivity
        positivity
      have hb0 : 0 ≤ θ (δ * psi A L s y) ^ 2 * (1 / (1 + (δ * psi A L s y) ^ 2) *
          A.nsq (A.kap + E) h y * Real.exp (-psi A L s y)) := by
        have := hN_nn (A.kap + E) h y
        positivity
      calc ENNReal.ofReal (2 ^ n * (1 / (1 + (δ * psi A L s y) ^ 2) *
            A.nsq (A.kap + E) G y * Real.exp (-psi A L s y)))
          ≤ ENNReal.ofReal (2 ^ n * (32 / 31 * (A.nsq (A.kap + E)
              (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y *
              (wT T (δ * psi A L s y) * Real.exp (-psi A L s y))) +
              32 * (θ (δ * psi A L s y) ^ 2 * (1 / (1 + (δ * psi A L s y) ^ 2) *
                A.nsq (A.kap + E) h y * Real.exp (-psi A L s y))))) := by
            apply ENNReal.ofReal_le_ofReal
            rw [hnG]
            exact hreal
        _ = ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal (32 / 31) * ENNReal.ofReal (A.nsq (A.kap + E)
              (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y *
              (wT T (δ * psi A L s y) * Real.exp (-psi A L s y))) +
              ENNReal.ofReal 32 * ENNReal.ofReal (θ (δ * psi A L s y) ^ 2 *
                (1 / (1 + (δ * psi A L s y) ^ 2) *
                A.nsq (A.kap + E) h y * Real.exp (-psi A L s y)))) := by
            have h2n : (0:ℝ) ≤ 2 ^ n := by positivity
            have h3 : (0:ℝ) ≤ 32 / 31 := by norm_num
            have h4 : (0:ℝ) ≤ 32 := by norm_num
            rw [ENNReal.ofReal_mul h2n, ENNReal.ofReal_add (mul_nonneg h3 ha0) (mul_nonneg h4 hb0),
              ENNReal.ofReal_mul h3, ENNReal.ofReal_mul h4]
        _ ≤ _ := by gcongr
    have hfac : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal (32 / 31) * (nz A τ).indicator (fun y =>
          ENNReal.ofReal (A.nsq (A.kap + E) (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y *
            (wT T (δ * psi A L s y) * Real.exp (-psi A L s y)))) y +
          ENNReal.ofReal 32 * {y | δ * psi A L s y ≤ -T + 1}.indicator (fun y =>
            ENNReal.ofReal (1 / (1 + (δ * psi A L s y) ^ 2) *
              A.nsq (A.kap + E) h y * Real.exp (-psi A L s y))) y) ∂A.mu := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal (32 / 31) * (∫⁻ y in nz A τ,
          ENNReal.ofReal (A.nsq (A.kap + E) (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y *
            (wT T (δ * psi A L s y) * Real.exp (-psi A L s y))) ∂A.mu) +
          ENNReal.ofReal 32 * ∫⁻ y in {y | δ * psi A L s y ≤ -T + 1},
            ENNReal.ofReal (1 / (1 + (δ * psi A L s y) ^ 2) *
              A.nsq (A.kap + E) h y * Real.exp (-psi A L s y)) ∂A.mu) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ ((hggm.indicator hSm).const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hnzm,
            lintegral_indicator hSm]
      _ ≤ ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal (32 / 31) * ENNReal.ofReal (62 * K) +
          ENNReal.ofReal 32 * ENNReal.ofReal (K / 8)) := by
          gcongr
          all_goals first | exact hFbd' | exact hT0 T hTT0
      _ = ENNReal.ofReal (34 / δ * (resConst n * ∑ P ∈ hS.toFinset, resSq A E L s P (f P))) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hK, resConst]
          field_simp
          ring
end GlobalTheory
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000
theorem solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), 1 ≤ n → ∀ (E L : La) (s : Fin n → ι → Y → ℂ), (∀ k, A.IsSec L (s k)) → ∀ hS : (A.zeroSet s).Finite, (∀ P ∈ A.zeroSet s, jacAt A s P ≠ 0) → (∀ y, A.sqn L s y ≤ 1) → ∀ δ : ℝ, 0 < δ → (∀ α ∈ Set.Icc (1 : ℝ) (1 + δ), ∀ i y, y ∈ (A.chart i).source → y ∉ A.zeroSet s → ∀ ξ : Fin n → ℂ, 0 ≤ A.leviAt i (fun x => A.ph E i x + α * psi A L s x) y ξ) → ∀ (Λ : La) (τ : ι → Y → ℂ) (z : Y → V n) (β : ι → Y → ℂ), (A.IsSec Λ τ ∧ A.Pos Λ (fun _ => 0) ∧ Etale A (nz A τ) z ∧ A.IsFrameOn (A.kap + E) (nz A τ) β ∧ Dense (nz A τ) ∧ ∃ C : ℝ, 0 < C ∧ ∀ y, A.nsq Λ τ y ≤ C * A.sqn L s y) → ∀ f : Y → ℂ, ∃ F : ι → Y → ℂ, A.IsSec (A.kap + E) F ∧ (∀ P ∈ A.zeroSet s, F (A.pick P) P = f P) ∧ ∫⁻ y, ENNReal.ofReal (2 ^ n * (1 / (1 + (δ * psi A L s y) ^ 2) * A.nsq (A.kap + E) F y * Real.exp (-psi A L s y))) ∂A.mu ≤ ENNReal.ofReal (34 / δ * (resConst n * ∑ P ∈ hS.toFinset, resSq A E L s P (f P))) := by
  first | exact @GlobalTheory.l2_extension_of_etale_coordinates | exact GlobalTheory.l2_extension_of_etale_coordinates | (intros; apply GlobalTheory.l2_extension_of_etale_coordinates <;> assumption)
