-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_mToK_integralM_eq_setIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:34:13.453389+00:00
-- url     : https://prove2.me/submissions/630a84eb-27fe-422f-bb73-3ec84f027fc9

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_78.hex_e0.Thm_Auto_aux_integral_realVector_zero
public import Theorems.hex_82.hex_4e.Thm_Auto_integralFctKernelAtScale_eq


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ) (z : RealVector 1 × ℝ) :
    mToK 1 (by omega) (aux_leftBumpOneShort_integralM s psi) z =
      ∫ t : ℝ in Set.Icc (1 : ℝ) 2, aux_leftBumpOneShort_scaleK s psi t z := by
  unfold mToK
  rw [aux_integral_realVector_zero]
  have hpoint : mToKPoint 1 (by omega) z (default : RealVector 0) =
      ((fun _ : Fin 1 => z.1 0 + z.2), fun _ : Fin 1 => z.2) := by
    apply Prod.ext <;> funext i <;> fin_cases i <;>
      simp [mToKPoint, lastIndex, coordinateSum]
  rw [hpoint]
  unfold aux_leftBumpOneShort_integralM aux_leftBumpOneShort_scaleK
  rw [integralFctKernelAtScale_eq s hs.ne' (fun x => psi x)
    (WithLp.toLp 2 ![z.1 0 + z.2, z.2])]
  apply integral_congr_ae
  filter_upwards [] with t
  simp
  ring
end Auto
