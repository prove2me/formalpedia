-- Prove2me | solution 1 for Auto.aux_diagonalBand_partialSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:56.156817+00:00
-- url     : https://prove2.me/submissions/e2d0eeb7-86bd-4998-90c9-066126747016

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_8f.hex_6e.Thm_Auto_aux_initialSmoothing_eq
public import Theorems.hex_e0.hex_81.Thm_Auto_aux_diagonalBand_eq_smoothing_sub

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (D : ReductionData) (hsupport : aux_frequencyDiagonalBound D) (H : ℕ) (j : ℤ) :
    (∑ h ∈ Finset.range (H + 1), aux_diagonalBandKernel D.kernel D.a h j) =
      D.kernel j - aux_largeScaleSmoothing (D.kernel j) ((2 : ℝ) ^ H * D.a j) := by
  induction H with
  | zero =>
      simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [aux_diagonalBand_eq_smoothing_sub D.kernel D.kernel_memW0 D.a D.a_spaced 0 j]
      simpa [rhoLowerScale, rhoUpperScale] using congrArg
        (fun f => f - aux_largeScaleSmoothing (D.kernel j) (D.a j))
        (aux_initialSmoothing_eq D hsupport j)
  | succ H ih =>
      have hindex : Nat.succ H + 1 = Nat.succ (H + 1) := by omega
      rw [hindex, Finset.sum_range_succ, ih,
        aux_diagonalBand_eq_smoothing_sub D.kernel D.kernel_memW0 D.a D.a_spaced
          (H + 1) j]
      simp only [rhoLowerScale, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one,
        rhoUpperScale]
      ring
end Auto
