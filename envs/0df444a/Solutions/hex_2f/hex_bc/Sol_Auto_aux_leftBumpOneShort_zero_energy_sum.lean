-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_zero_energy_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:14.081157+00:00
-- url     : https://prove2.me/submissions/853584ca-3c89-4e9c-a6aa-824f1003f041

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_ed.hex_3b.Thm_Auto_aux_leftBumpOneShort_integralM_zero_of_kernel_zero
public import Theorems.hex_6b.hex_ee.Thm_Auto_aux_leftBumpOneShort_prismForm_zero

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {d J : ℕ} (c : ℝ) (hc : 0 < c) (psi : SchwartzMap ℝ ℝ)
    (hzero : (fun v : RealPlane => c * integralFctKernel (fun x => psi x)
      (WithLp.toLp 2 ![v.1, v.2])) = 0)
    (a : ℤ → ℝ) (f : ReductionNormalizedTuple (d + 1))
    (P : ℝ) (E : Fin J → ℝ≥0∞)
    (henergy : ∀ j : Fin J,
      E j = ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi)
          (fun i x =>
            Auto.aux_aToLambda.transformedFunctions f.1 i x))) :
    ∑ j : Fin J, ENNReal.ofReal P * E j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [henergy j,
    aux_leftBumpOneShort_integralM_zero_of_kernel_zero c hc psi hzero (a (j : ℤ))]
  simp [aux_leftBumpOneShort_prismForm_zero]
end Auto
