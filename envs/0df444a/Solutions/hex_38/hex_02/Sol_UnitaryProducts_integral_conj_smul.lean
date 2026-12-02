-- Prove2me | solution 1 for UnitaryProducts.integral_conj_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:19:57.982452+00:00
-- url     : https://prove2.me/submissions/e8718550-b836-4b09-9aec-f10c72c476fd

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_4a.hex_c4.Thm_UnitaryProducts_summable_norm_conj_terms
public import Theorems.hex_b8.hex_a4.Thm_UnitaryProducts_hasSum_conj
public import Theorems.hex_e7.hex_92.Thm_UnitaryProducts_integral_ofReal_pow

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] (H E : 𝕄) (p : ℕ) :
    (∫ τ in (0 : ℝ)..1, ((τ : ℂ) ^ p) • (evol H (-τ) * E * evol H τ))
      = ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ * ((n : ℂ) + p + 1)⁻¹) • (((I • adL H) ^ n) E) := by
  set v : ℕ → 𝕄 := fun n ↦ ((I • adL H) ^ n) E with hv
  set F : ℕ → ℝ → 𝕄 := fun n τ ↦ ((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ (n + p)) • v n with hF
  have hcont : ∀ n, Continuous (F n) := fun n ↦
    ((continuous_const.mul ((Complex.continuous_ofReal).pow _)).smul continuous_const)
  have hInt : ∀ n, MeasureTheory.IntegrableOn (F n) (Ioc (0 : ℝ) 1) := fun n ↦
    (hcont n).integrableOn_Ioc
  have hb : Summable (fun n ↦ (Nat.factorial n : ℝ)⁻¹ * ‖v n‖) :=
    (summable_norm_conj_terms H E 1).congr fun n ↦ by rw [norm_smul]; simp [hv]
  have hptwise (n : ℕ) (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
      ‖F n τ‖ ≤ (Nat.factorial n : ℝ)⁻¹ * ‖v n‖ := by
    simp only [hF, norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ.1]
    gcongr
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hτ.1.le hτ.2)
  have hbnd (n : ℕ) : (∫ τ in Ioc (0 : ℝ) 1, ‖F n τ‖) ≤ (Nat.factorial n : ℝ)⁻¹ * ‖v n‖ := by
    simpa using MeasureTheory.setIntegral_mono_on (hInt n).norm
      (MeasureTheory.integrableOn_const (C := (Nat.factorial n : ℝ)⁻¹ * ‖v n‖) (by simp))
      measurableSet_Ioc (hptwise n)
  have hsummable_int : Summable (fun n ↦ ∫ τ in Ioc (0 : ℝ) 1, ‖F n τ‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) hbnd hb
  have hHS := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)) hInt hsummable_int
  -- the pointwise sum
  have hpt (τ : ℝ) : (∑' n, F n τ) = ((τ : ℂ) ^ p) • (evol H (-τ) * E * evol H τ) := by
    rw [← ((hasSum_conj H E τ).const_smul ((τ : ℂ) ^ p)).tsum_eq]
    exact tsum_congr fun n ↦ by simp only [hF, hv, smul_smul, pow_add]; ring_nf
  have hterm (n : ℕ) : (∫ τ in Ioc (0 : ℝ) 1, F n τ)
      = ((Nat.factorial n : ℂ)⁻¹ * ((n : ℂ) + p + 1)⁻¹) • v n := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [hF, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      integral_ofReal_pow]
    congr 2; push_cast; ring
  rw [intervalIntegral.integral_of_le zero_le_one, ← tsum_congr hterm, hHS.tsum_eq]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ (hpt τ).symm
end UnitaryProducts
