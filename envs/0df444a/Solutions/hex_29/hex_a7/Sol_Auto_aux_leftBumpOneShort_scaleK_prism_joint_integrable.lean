-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_scaleK_prism_joint_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:32.788424+00:00
-- url     : https://prove2.me/submissions/29d72271-d2aa-46fc-9293-8c06246e4da8

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_27.hex_2c.Thm_Auto_aux_leftBumpOneShort_parameterized_prismIntegrand
public import Theorems.hex_cf.hex_90.Thm_Auto_aux_leftBumpOneShort_scaleK_prism_core_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (d : ℕ) (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ) :
    Integrable (fun q : ℝ ×
      ((RealVector 1 × RealVector 1) × RealVector (d + 1)) =>
      aux_leftBumpOneShort_scaleK s psi q.1 (q.2.1.2 - q.2.1.1,
        coordinateSum q.2.1.1 + coordinateSum q.2.2) *
        ∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
          F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
            (prismPoint (n := d + 1) (k := 1) (by omega) (by omega) q.2.1 q.2.2 h i))
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) := by
  exact aux_leftBumpOneShort_parameterized_prismIntegrand d
    (volume.restrict (Set.Icc (1 : ℝ) 2)) (aux_leftBumpOneShort_scaleK s psi)
    (by
      unfold aux_leftBumpOneShort_scaleK Auto.aux_bf_realRescaled
      fun_prop) F (aux_leftBumpOneShort_scaleK_prism_core_integrable d s hs psi F)
end Auto
