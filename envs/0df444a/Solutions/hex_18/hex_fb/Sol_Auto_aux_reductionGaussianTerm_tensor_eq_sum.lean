-- Prove2me | solution 1 for Auto.aux_reductionGaussianTerm_tensor_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:00:32.998456+00:00
-- url     : https://prove2.me/submissions/1b9b07db-0313-4ec9-86ca-9e842bc725cc

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_24.hex_6a.Thm_Auto_aux_reductionGamma_terminal_sandwich

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (N : ℕ) (j : ℤ) :
    tensorSquareExtension 2 (by omega) (Fin.last 1)
      (aux_reductionGaussianTerm D h w N j) (reductionSigma D h j) =
      fun y => ∑ b ∈ w.bracket.B.attach,
        (C_increaseDataGaussianExpansion * Real.rpow 2 (-((h : ℝ) / 3)) *
          gaussianExpansionWeight (aux_reductionFinTwoNatEnum N)) *
        sandwichKernel (aux_reductionGamma hn D h w b.1 b.2 (aux_reductionFinTwoNatEnum N))
          (aux_sMultiplierTensorSquare
            (aux_reductionGamma hn D h w b.1 b.2 (aux_reductionFinTwoNatEnum N)))
          (Fin.last 1) j y := by
  funext y
  simp_rw [aux_reductionGamma_terminal_sandwich]
  unfold tensorSquareExtension tensorSquare
  unfold aux_reductionGaussianTerm aux_reductionGaussianSum aux_reductionFinTwoNatEnum
  simp only [Fin.reduceLast, Fin.isValue, Real.rpow_eq_pow]
  rw [← Finset.sum_attach]
  rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  ring
end Auto
