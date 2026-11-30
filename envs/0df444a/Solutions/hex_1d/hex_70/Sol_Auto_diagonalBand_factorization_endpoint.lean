-- Prove2me | solution 1 for Auto.diagonalBand_factorization_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:31.803079+00:00
-- url     : https://prove2.me/submissions/679251c6-d88e-462a-b6e1-edd2df989d2f

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_06.hex_51.Thm_Auto_reduction_rho_sigmaSq_reconstruct
public import Theorems.hex_ec.hex_4a.Thm_Auto_aux_diagonalConvolution_assoc
public import Theorems.hex_ab.hex_8c.Thm_Auto_aux_realConvolution_memW0
public import Theorems.hex_d1.hex_7f.Thm_Auto_rhoKernelsReduction
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (D : ReductionData) (h : ℕ) (j : ℤ) :
    aux_diagonalBandKernel D.kernel D.a h j =
      fun v => ∫ p : ℝ,
        reductionNKernel 2 D h j (v.1 - p, v.2 - p) *
          realConvolution (reductionSigma D h j) (reductionSigma D h j) p := by
  have hrho : MemW0 (rhoKernel 2 D.a h j) :=
    (rhoKernelsReduction (by omega) D.a D.a_spaced h j).1
  have hsigma : MemW0 (reductionSigma D h j) := by
    simpa [reductionSigma] using squareRootGaussianDifference_memW0
      (smul_mem_A D.a_spaced (by positivity)) j
  have hsigmaSq : MemW0 (realConvolution (reductionSigma D h j)
      (reductionSigma D h j)) :=
    aux_realConvolution_memW0 _ _ hsigma hsigma
  funext v
  unfold aux_diagonalBandKernel aux_diagonalConvolution reductionNKernel
  rw [aux_diagonalConvolution_assoc (D.kernel j) (rhoKernel 2 D.a h j)
    (realConvolution (reductionSigma D h j) (reductionSigma D h j))
    (D.kernel_memW0 j) hrho hsigmaSq v]
  rw [reduction_rho_sigmaSq_reconstruct D h j]
end Auto
