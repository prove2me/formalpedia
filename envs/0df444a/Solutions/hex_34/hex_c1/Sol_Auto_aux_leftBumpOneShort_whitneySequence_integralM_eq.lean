-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_whitneySequence_integralM_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:37:44.769132+00:00
-- url     : https://prove2.me/submissions/f60f1b1c-6adc-4c6d-ac97-3973dd4d8d79

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_68.hex_4a.Thm_Auto_planeRescale_integralFctKernel_eq


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (c : ℝ) (psi : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) :
    aux_whitneySequence
      (fun v : RealPlane => c * integralFctKernel (fun x => psi x)
        (WithLp.toLp 2 ![v.1, v.2])) a =
      fun j y => c * aux_leftBumpOneShort_integralM (a j) psi y := by
  funext j y
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y.1 0, y.2 0]
  have hu0 : u 0 = y.1 0 := by simp [u]
  have hu1 : u 1 = y.2 0 := by simp [u]
  have hbase := planeRescale_integralFctKernel_eq (a j) (fun x => psi x) u
  change (a j)⁻¹ ^ 2 *
      (c * integralFctKernel (fun x => psi x)
        (WithLp.toLp 2 ![(a j)⁻¹ * y.1 0, (a j)⁻¹ * y.2 0])) = _
  rw [hu0, hu1] at hbase
  have hbase' : (a j)⁻¹ ^ 2 *
      integralFctKernel (fun x => psi x)
        (WithLp.toLp 2 ![(a j)⁻¹ * y.1 0, (a j)⁻¹ * y.2 0]) =
      aux_integralFctKernelAtScale (a j) (fun x => psi x) u := by
    simpa [aux_planeRescale] using hbase
  calc
    (a j)⁻¹ ^ 2 *
        (c * integralFctKernel (fun x => psi x)
          (WithLp.toLp 2 ![(a j)⁻¹ * y.1 0, (a j)⁻¹ * y.2 0])) =
        c * ((a j)⁻¹ ^ 2 * integralFctKernel (fun x => psi x)
          (WithLp.toLp 2 ![(a j)⁻¹ * y.1 0, (a j)⁻¹ * y.2 0])) := by ring
    _ = c * aux_integralFctKernelAtScale (a j) (fun x => psi x) u := by rw [hbase']
    _ = c * aux_leftBumpOneShort_integralM (a j) psi y := by
      simp [aux_leftBumpOneShort_integralM, u]
end Auto
