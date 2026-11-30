-- Prove2me | solution 1 for Auto.aux_diagonalTranslate_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:04:25.53255+00:00
-- url     : https://prove2.me/submissions/a09aeb20-e69a-4fa6-babc-bc050689ab16

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (M : RealPlane → ℝ) (hM : MemW0 M) (v : RealPlane) :
    Integrable (fun p : ℝ => M (v.1 - p, v.2 - p)) := by
  let S : RealPlane → ℝ := M ∘ aux_diagonalShear
  have hS : MemW0 S :=
    aux_memW0_comp_continuousLinearEquiv hM aux_diagonalShear
  have hG : MemW0 (fun q : ℝ => M ((v.1 - v.2) + q, q)) := by
    simpa [S, Function.comp_def, aux_diagonalShear] using
      hS.aux_memW0_slice_of_addHaar (v.1 - v.2)
  have hGint : Integrable (fun q : ℝ => M ((v.1 - v.2) + q, q)) :=
    aux_memW0_integrable_of_addHaar hG
  have hmp : MeasurePreserving (fun p : ℝ => v.2 - p) volume volume := by
    convert (Measure.measurePreserving_neg (volume : Measure ℝ)).comp
      (measurePreserving_sub_right (volume : Measure ℝ) v.2) using 1
    funext p
    simp only [Function.comp_apply]
    change v.2 - p = -(p - v.2)
    ring
  have hcomp := hmp.integrable_comp_of_integrable hGint
  convert hcomp using 1
  funext p
  dsimp
  ring_nf
end Auto
