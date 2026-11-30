-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_source_row_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:28:24.095862+00:00
-- url     : https://prove2.me/submissions/d7ba9e4a-b401-408e-a7be-311d7d440eec

import Mathlib
import Theorems.hex_d2.hex_02.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_finite
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Theorems.hex_37.hex_de.Thm_AvramDividend_Classical_avram_locmoll_band_step_integral_with_initial
import Theorems.hex_72.hex_e4.Thm_AvramDividend_Classical_avram_locmoll_band_source_corrected_cost_identity
import Theorems.hex_da.hex_e5.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_cell_reserve_gap
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (θ : ℝ≥0)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω)
    (f : ℝ → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf : ∀ y, |f y| ≤ M) (hLip : ∀ a b, b ≤ a → |f a-f b| ≤ K*(a-b))
    (v : ℕ → ℝ≥0) (N : ℕ) (hv : Monotone v) (h0 : v 0 = 0) (hN : v N = θ)
    (hc : ∀ t ∈ Ioc (0 : ℝ) (θ : ℝ), ∃ i ∈ Finset.range N,
      t ∈ Ioc (v i : ℝ) (v (i+1) : ℝ) ∧
      ∀ j ∈ Finset.range N, t ∈ Ioc (v j : ℝ) (v (j+1) : ℝ) → j = i) :
    let μ := (dividendMeasure D ω).restrict (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))
    let E : ℝ≥0 → ℝ := fun r => Real.exp (-(q*(r : ℝ)))
    let Y : ℝ≥0 → ℝ := fun r => x + X.X r ω - rightLimit D r ω
    let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
    let Source := ∑ i ∈ Finset.range N,
      ((E (v (i+1)) - E (v i))*f (Y (v i)) + E (v (i+1))*(f (Z i)-f (Y (v i))))
    ‖Source‖ ≤ 2*M+K*(μ Set.univ).toReal := by 
  classical
  intro μ E Y Z Source
  let B : ℝ≥0 → ℝ := fun r =>
    if r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else Y r
  let cost : ℕ → ℝ := fun i =>
    if v i < v (i+1) then E (v (i+1))*(f (Z i)-f (B (v (i+1)))) else 0
  haveI : IsFiniteMeasure μ := avram_locmoll_band_eligible_measure_finite X x q D hD ω θ
  have he (r : ℝ≥0) : 0 ≤ E r ∧ E r ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq r.2))⟩
  have hsupp : ∀ᵐ t ∂μ, t ∈ Icc 0 (θ : ℝ) := by
    have hs : MeasurableSet (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ)) := (avram_p4_d_dividend_original_paymentTimes_measurableSet (ruinTime X x D ω)).inter measurableSet_Iic
    filter_upwards [ae_restrict_mem hs] with t ht
    exact ⟨ht.1.1,ht.2⟩
  have hm := avram_locmoll_band_step_integral_with_initial μ (fun i => (v i : ℝ)) N (θ : ℝ)
    (fun i j hij => NNReal.coe_le_coe.mpr (hv hij)) (by exact_mod_cast h0) hsupp hc
    (fun _ => 1) 1 (fun _ => 1) rfl (fun _ _ => Filter.Eventually.of_forall fun _ _ => rfl)
  simp only [integral_const,Measure.real_def,smul_eq_mul,mul_one] at hm
  have hm' : (∑ i ∈ Finset.range N, (μ (Ioc (v i : ℝ) (v (i+1) : ℝ))).toReal) ≤ (μ univ).toReal := by
    linarith [ENNReal.toReal_nonneg (a := μ {0})]
  have hcost (i : ℕ) (hi : i ∈ Finset.range N) :
      ‖cost i‖ ≤ K*(μ (Ioc (v i : ℝ) (v (i+1) : ℝ))).toReal := by
    by_cases hl : v i < v (i+1)
    · have hr : v (i+1) ≤ θ := hN ▸ hv (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      have hg := avram_locmoll_band_eligible_cell_reserve_gap X x D hD ω θ (v i) (v (i+1)) hl hr hθ
      change B (v (i+1)) ≤ Z i ∧ Z i-B (v (i+1)) = _ at hg
      dsimp [cost]
      rw [if_pos hl,abs_mul,abs_of_nonneg (he _).1]
      calc
        _ ≤ |f (Z i)-f (B (v (i+1)))| := mul_le_of_le_one_left (abs_nonneg _) (he _).2
        _ ≤ K*(Z i-B (v (i+1))) := hLip _ _ hg.1
        _ = _ := by rw [hg.2]
    · simp only [cost,if_neg hl,norm_zero]
      exact mul_nonneg hK ENNReal.toReal_nonneg
  have hs : Source = E θ*f (B θ) - E 0*f (Y 0) + ∑ i ∈ Finset.range N,cost i :=
    avram_locmoll_band_source_corrected_cost_identity X x q D hD ω θ f v N hv h0 hN
  have hprod (r : ℝ≥0) (y : ℝ) : ‖E r*f y‖ ≤ M := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (he r).1,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (he r).2).trans (hf y)
  rw [hs]
  calc
    _ ≤ ‖E θ*f (B θ)-E 0*f (Y 0)‖ + ‖∑ i ∈ Finset.range N,cost i‖ := norm_add_le _ _
    _ ≤ 2*M + ∑ i ∈ Finset.range N, K*(μ (Ioc (v i : ℝ) (v (i+1) : ℝ))).toReal := by
      have h := (norm_sub_le (E θ*f (B θ)) (E 0*f (Y 0))).trans
        (add_le_add (hprod θ (B θ)) (hprod 0 (Y 0)))
      have h' := (norm_sum_le (Finset.range N) cost).trans (Finset.sum_le_sum hcost)
      linarith
    _ ≤ _ := by rw [← Finset.mul_sum]; exact add_le_add_right (mul_le_mul_of_nonneg_left hm' hK) _
