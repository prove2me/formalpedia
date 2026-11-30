-- Prove2me | solution 1 for Auto.aux_aToLambda.oneTensorSquare_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:25:48.098939+00:00
-- url     : https://prove2.me/submissions/72a0b7d6-575d-4a60-96da-b84665b583f9

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_98.hex_0b.Thm_Auto_aux_aToLambda_schwartzMap_memW0_real
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (phi : SchwartzMap ℝ ℝ) :
    Auto.MemW0 (fun y : RealVector 1 × RealVector 1 =>
      phi (y.1 0) * phi (y.2 0)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector 1)) :=
    isAddHaarMeasure_volume_pi (Fin 1)
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector 1 × RealVector 1)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let e : RealVector 1 ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)
  let E : (RealVector 1 × RealVector 1) ≃L[ℝ] (ℝ × ℝ) := e.prodCongr e
  have hphi : Auto.MemW0 phi := schwartzMap_memW0_real phi
  have htensor : Auto.MemW0 (tensorSquare phi) :=
    aux_memW0_tensorSquare phi hphi
  have hraw := aux_memW0_comp_continuousLinearEquiv htensor E
  convert hraw using 1
  funext y
  simp [E, e, tensorSquare]
end Auto.aux_aToLambda
