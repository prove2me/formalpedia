-- Prove2me | solution 1 for Auto.integral_normSq_mul_normSq_signedSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:08:11.232134+00:00
-- url     : https://prove2.me/submissions/28c8a094-24aa-44de-8418-da4ce38803e9

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_de.hex_51.Thm_Auto_integrable_quadruple
public import Theorems.hex_5e.hex_a3.Thm_Auto_sign_sq_eq
public import Theorems.hex_7f.hex_38.Thm_Auto_normSq_mul_normSq_signedSum_eq
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (h29 : ExtraCancellation μ f) (i : Fin N) :
    (∫ x, ‖f i x‖ ^ 2 * ‖signedSum f i x‖ ^ 2 ∂μ)
      ≤ ∑ j : Fin N, ∫ x, ‖f i x‖ ^ 2 * ‖f j x‖ ^ 2 ∂μ := by
  have hquad : ∀ j k : Fin N,
      Integrable (fun x ↦ (f i x * conj (f i x)) * (f j x * conj (f k x))) μ := by
    intro j k
    have h := integrable_quadruple hf i j i k
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [map_mul]
    ring
  -- the complex integral, expanded
  have hC : (∫ x, ((‖f i x‖ ^ 2 * ‖signedSum f i x‖ ^ 2 : ℝ) : ℂ) ∂μ)
      = ∑ j : Fin N, ((((j : ℤ) - (i : ℤ)).sign : ℝ) : ℂ) ^ 2 *
          ∫ x, (f i x * conj (f i x)) * (f j x * conj (f j x)) ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        normSq_mul_normSq_signedSum_eq f i x),
      integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        ((hquad j k).const_mul _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ (fun k _ ↦ (hquad j k).const_mul _)]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [MeasureTheory.integral_const_mul]
      ring
    · intro k _ hk
      rw [MeasureTheory.integral_const_mul, h29.vanish i j k (Ne.symm hk), mul_zero]
  -- take real parts
  have hdiagpt : ∀ j : Fin N, ∀ x : α,
      (f i x * conj (f i x)) * (f j x * conj (f j x))
        = ((‖f i x‖ ^ 2 * ‖f j x‖ ^ 2 : ℝ) : ℂ) := by
    intro j x
    rw [Complex.ofReal_mul, Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hdiag : ∀ j : Fin N,
      (∫ x, (f i x * conj (f i x)) * (f j x * conj (f j x)) ∂μ)
        = ((∫ x, ‖f i x‖ ^ 2 * ‖f j x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro j
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hdiagpt j x),
      _root_.integral_complex_ofReal]
  rw [_root_.integral_complex_ofReal,
    Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ by rw [hdiag j])] at hC
  have hreal : (∫ x, ‖f i x‖ ^ 2 * ‖signedSum f i x‖ ^ 2 ∂μ)
      = ∑ j : Fin N, ((((j : ℤ) - (i : ℤ)).sign : ℝ)) ^ 2 *
          ∫ x, ‖f i x‖ ^ 2 * ‖f j x‖ ^ 2 ∂μ := by
    exact_mod_cast hC
  rw [hreal]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hnn : (0:ℝ) ≤ ∫ x, ‖f i x‖ ^ 2 * ‖f j x‖ ^ 2 ∂μ :=
    integral_nonneg fun x ↦ by positivity
  have hs : ((((j : ℤ) - (i : ℤ)).sign : ℝ)) ^ 2 ≤ 1 := by
    rw [sign_sq_eq j i]
    split_ifs <;> norm_num
  nlinarith [hnn, hs]
end Auto
