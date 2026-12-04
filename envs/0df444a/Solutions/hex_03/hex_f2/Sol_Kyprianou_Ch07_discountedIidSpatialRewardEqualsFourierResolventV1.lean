-- Prove2me | solution 1 for Kyprianou.Ch07.discountedIidSpatialRewardEqualsFourierResolventV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:51:24.035253+00:00
-- url     : https://prove2.me/submissions/d70eb922-e740-442c-a622-78277cb1b8ee

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (f g : ℝ → ℝ) (hfc : Continuous f)
    (hg : Continuous g) (hgI : Integrable g)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B)
    (hfg : ∀ x : ℝ, (f x:ℂ) =
      ∫ θ : ℝ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ))
    (r x : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    (∑' n : ℕ, r^n * ∫ z : Fin n → ℝ, f (x+∑ i,z i) ∂(Measure.pi fun _ => M)) =
      (∫ θ : ℝ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)*
        (1-(r:ℂ)*charFun M θ)⁻¹).re := by
  have realWalkExpectedTestFourierPowerV1 (M : Measure ℝ) [IsProbabilityMeasure M]
      (f g : ℝ → ℝ) (hg : Continuous g) (hgI : Integrable g)
      (hfg : ∀ x : ℝ, (f x:ℂ) =
        ∫ θ : ℝ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ))
      (n : ℕ) (x : ℝ) :
      (∫ z : Fin n → ℝ, (f (x+∑ i,z i):ℂ) ∂(Measure.pi fun _ => M)) =
        ∫ θ : ℝ, Complex.exp ((θ*x:ℝ)*Complex.I)*
          (g θ:ℂ)*(charFun M θ)^n := by
    let P := Measure.pi (fun _ : Fin n => M)
    let S (z : Fin n → ℝ) := ∑ i, z i
    let phase (θ t : ℝ) := Complex.exp ((θ*t:ℝ)*Complex.I)
    let F (p : ℝ × (Fin n → ℝ)) := phase p.1 (x+S p.2)*(g p.1:ℂ)
    have hS : Continuous S := continuous_finset_sum _ fun _ _ => continuous_apply _
    have hF : Continuous F := by
      dsimp only [F,phase]
      fun_prop
    have hPh (θ t : ℝ) : ‖phase θ t‖ = 1 := by simp [phase,Complex.norm_exp]
    have hFI : Integrable F (volume.prod P) := by
      refine ((measurePreserving_fst (μ := volume) (ν := P)).integrable_comp_of_integrable hgI.norm).mono'
        hF.aestronglyMeasurable ?_
      exact Eventually.of_forall fun p => by
        dsimp only [F, Function.comp_def]
        simp only [norm_mul,hPh,Complex.norm_real,one_mul] <;> exact le_rfl
    change (∫ z, (f (x+S z):ℂ) ∂P) = _
    simp only [hfg]
    rw [← integral_integral_swap (f := fun θ z => F (θ,z)) hFI]
    apply integral_congr_ae
    refine Eventually.of_forall fun θ => ?_
    have he (z : Fin n → ℝ) : phase θ (x+S z) = phase θ x * phase θ (S z) := by
      dsimp only [phase]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hP : (∫ z, phase θ (S z) ∂P) = (charFun M θ)^n := by
      have hprod (z : Fin n → ℝ) : phase θ (S z) = ∏ i, phase θ (z i) := by
        dsimp only [phase,S]
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        simp only [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hprod]
      have hChar : charFun M θ = ∫ z, phase θ z ∂M := by
        rw [charFun_apply_real]
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by simp [phase] <;> push_cast <;> ring
      rw [hChar]
      simpa using (integral_fintype_prod_eq_pow (μ := M) (f := phase θ) (ι := Fin n))
    change (∫ z, phase θ (x+S z)*(g θ:ℂ) ∂P) = _
    simp only [he]
    simp_rw [show ∀ z, phase θ x*phase θ (S z)*(g θ:ℂ) =
      (phase θ x*(g θ:ℂ))*phase θ (S z) by intro z; ring]
    rw [integral_const_mul,hP]


  have complexSpectralWeightAbelResummationV1
      (W z : ℝ → ℂ) (hW : Integrable W) (hWM : Measurable W)
      (hz : Measurable z) (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (hZ : ∀ θ, ‖z θ‖ ≤ r) :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ∫ θ, W θ * (z θ)^n)
        atTop (𝓝 (∫ θ, W θ * (1-z θ)⁻¹)) := by
    let H (n : ℕ) (θ : ℝ) := W θ * (z θ)^n
    let F (N : ℕ) (θ : ℝ) := ∑ n ∈ Finset.range N, H n θ
    have hHM (n : ℕ) : Measurable (H n) := hWM.mul (hz.pow_const n)
    have hHMul (n : ℕ) (θ : ℝ) : ‖H n θ‖ ≤ ‖W θ‖ * r^n := by
      dsimp only [H]
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZ _) _) (norm_nonneg _)
    have hHI (n : ℕ) : Integrable (H n) := by
      apply hW.norm.mono' (hHM n).aestronglyMeasurable
      exact Eventually.of_forall fun θ => (hHMul n θ).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr.le))
    have hdom (N : ℕ) (θ : ℝ) : ‖F N θ‖ ≤ (1-r)⁻¹*‖W θ‖ := by
      calc
        _ ≤ ∑ n ∈ Finset.range N, ‖H n θ‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, ‖W θ‖ * r^n := Finset.sum_le_sum fun n _ => hHMul n θ
        _ ≤ _ := by
          rw [← Finset.mul_sum,mul_comm ((1-r)⁻¹)]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact ((hasSum_geometric_of_lt_one hr0 hr).summable.sum_le_tsum _
            (fun n _ => pow_nonneg hr0 n)).trans_eq (tsum_geometric_of_lt_one hr0 hr)
    have hpt (θ : ℝ) : Tendsto (fun N => F N θ) atTop (𝓝 (W θ * (1-z θ)⁻¹)) := by
      have h := (hasSum_geometric_of_norm_lt_one ((hZ θ).trans_lt hr)).tendsto_sum_nat
      simpa only [F,H,← Finset.mul_sum] using h.const_mul (W θ)
    have hConv := tendsto_integral_of_dominated_convergence (fun θ => (1-r)⁻¹*‖W θ‖)
      (fun N => (Finset.measurable_sum _ fun n _ => hHM n).aestronglyMeasurable)
      (hW.norm.const_mul _) (fun N => Eventually.of_forall (hdom N)) (Eventually.of_forall hpt)
    have he (N : ℕ) : (∫ θ, F N θ) = ∑ n ∈ Finset.range N, ∫ θ, H n θ :=
      integral_finset_sum _ (fun n _ => hHI n)
    change Tendsto (fun N : ℕ => ∫ θ, F N θ) atTop (𝓝 (∫ θ, W θ * (1-z θ)⁻¹)) at hConv
    simpa only [he,H] using hConv

  let W (θ : ℝ) := Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)
  let z (θ : ℝ) := (r:ℂ)*charFun M θ
  have hWc : Continuous W := by dsimp only [W]; fun_prop
  have hW : Integrable W := by
    refine hgI.norm.mono' hWc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    simp [W,norm_mul,Complex.norm_exp,Complex.norm_real]
  have hz : Measurable z := measurable_const.mul measurable_charFun
  have hzN (θ : ℝ) : ‖z θ‖ ≤ r := by
    rw [show z θ = (r:ℂ)*charFun M θ from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0]
    exact (mul_le_mul_of_nonneg_left (norm_charFun_le_one _) hr0).trans_eq (mul_one _)
  let e (n : ℕ) := ∫ z : Fin n → ℝ, f (x+∑ i,z i) ∂(Measure.pi fun _ => M)
  have heB (n : ℕ) : ‖e n‖ ≤ B := by
    dsimp only [e]
    have hpt : ∀ᵐ v : Fin n → ℝ ∂(Measure.pi fun _ => M), ‖f (x+∑ i,v i)‖ ≤ B :=
      Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hf _
    simpa [Measure.real] using (norm_integral_le_of_norm_le_const hpt)
  have heS : Summable (fun n => r^n * e n) := by
    apply Summable.of_norm_bounded ((hasSum_geometric_of_lt_one hr0 hr).summable.mul_right B)
    intro n
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hr0 _)]
    exact mul_le_mul_of_nonneg_left (heB n) (pow_nonneg hr0 _)
  have hC := complexSpectralWeightAbelResummationV1 W z hW hWc.measurable hz r hr0 hr hzN
  have hR := Complex.continuous_re.continuousAt.tendsto.comp hC
  have hE (N : ℕ) : ((∑ n ∈ Finset.range N, ∫ θ, W θ*(z θ)^n):ℂ).re =
      ∑ n ∈ Finset.range N, r^n*e n := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have he : (∫ θ, W θ*(z θ)^n) = (r:ℂ)^n*(e n:ℂ) := by
      simp_rw [show ∀ θ, W θ*(z θ)^n=(r:ℂ)^n*(W θ*(charFun M θ)^n) by
        intro θ; dsimp only [z]; rw [mul_pow]; ring]
      rw [integral_const_mul]
      congr 1
      have ha := realWalkExpectedTestFourierPowerV1 M f g hg hgI hfg n x
      dsimp only [e]
      rw [← integral_complex_ofReal]
      exact ha.symm
    rw [he,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  have hS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r^n * e n) atTop
      (𝓝 (∫ θ, W θ*(1-z θ)⁻¹).re) := by
    simpa only [Function.comp_def,hE] using hR
  exact tendsto_nhds_unique heS.hasSum.tendsto_sum_nat hS

