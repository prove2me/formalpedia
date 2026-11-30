-- Prove2me | solution 1 for Auto.aux_memW0_shear_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:46.297761+00:00
-- url     : https://prove2.me/submissions/4802c3ae-bc93-45e1-87fc-8ad04c11e32b

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_97.hex_11.Thm_Auto_aux_standardBump_memW0
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {f : RealPlane → ℝ} (hf : MemW0 f) (t : ℝ) :
    MemW0 (fun z : RealPlane × ℝ =>
      standardBump z.2 * (f (z.1 - z.2 • (t, t)) - f z.1)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let P : RealPlane × ℝ → ℝ := fun z => f z.1 * standardBump z.2
  have hP : MemW0 P := by
    simpa [P] using hf.aux_mul_prod aux_standardBump_memW0
  have hPs : MemW0 (P ∘ Auto.aux_convolutionAlongShear (t, t)) :=
    Auto.aux_memW0_comp_continuousLinearEquiv hP _
  have hsub := Auto.aux_memW0_sub hPs hP
  convert hsub using 1
  funext z
  rcases z with ⟨v, q⟩
  dsimp [P, Function.comp_def, Auto.aux_convolutionAlongShear]
  ring
end Auto
