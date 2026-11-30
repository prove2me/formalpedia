-- Prove2me | solution 1 for Auto.inductPositiveTermsReductionWhitneyProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:06:03.60353+00:00
-- url     : https://prove2.me/submissions/f3a67986-c306-4e2e-8265-9c980b3afd44

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_f4.hex_a9.Thm_Auto_inductPositiveTermsReductionWhitney
public import Theorems.hex_39.hex_e5.Thm_Auto_aux_whitneyProduct_product_sequence_eq
public import Theorems.hex_b7.hex_b3.Thm_Auto_aux_whitneyProduct_kernelSequenceSeminorm_zero
public import Theorems.hex_e3.hex_61.Thm_Auto_aux_whitneyProduct_whitneyProductSequence_zero
public import Theorems.hex_e3.hex_e2.Thm_Auto_aux_kernelSequenceSeminorm_const_mul
public import Theorems.hex_ea.hex_c9.Thm_Auto_existsUniversalPair


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ 1) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_whitneyProductSequence psi a) ≤
        ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyProduct n) := by
  by_cases hpsi : psi = 0
  · subst psi
    rw [aux_whitneyProduct_whitneyProductSequence_zero a,
      aux_whitneyProduct_kernelSequenceSeminorm_zero]
    exact bot_le
  · obtain ⟨phi0, phi1, hpair⟩ := existsUniversalPair
    let Psi := aux_whitneyProduct_productData psi hsupport hderiv hpsi
    have hordinary := inductPositiveTermsReductionWhitney hn a ha phi0 phi1 hpair Psi
    rw [aux_whitneyProduct_product_sequence_eq psi hsupport hderiv hpsi a,
      aux_kernelSequenceSeminorm_const_mul (by omega) (by omega)
        ((2 : ℝ) ^ 12) (by positivity)]
    calc
      ENNReal.ofReal ((2 : ℝ) ^ 12) *
          kernelSequenceSeminorm n 1 (by omega) (by omega)
            (aux_whitneySequence Psi.kernel a) ≤
          ENNReal.ofReal ((2 : ℝ) ^ 12) *
            ENNReal.ofReal (C_inductPositiveTermsReductionWhitney n) := by
              exact mul_le_mul_of_nonneg_left hordinary bot_le
      _ = ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyProduct n) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            rfl
end Auto
