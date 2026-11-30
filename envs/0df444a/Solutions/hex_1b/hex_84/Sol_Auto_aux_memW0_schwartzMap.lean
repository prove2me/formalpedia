-- Prove2me | solution 1 for Auto.aux_memW0_schwartzMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:32:30.002952+00:00
-- url     : https://prove2.me/submissions/9f701550-92b0-483e-8c0e-a47903f5833d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_ef.hex_51.Thm_Auto_SchwartzMap_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (F : SchwartzMap (RealVector n) ℝ) :
    MemW0 F := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector n)) :=
    isAddHaarMeasure_volume_pi (Fin n)
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] RealVector n :=
    EuclideanSpace.equiv (Fin n) ℝ
  have hE : MemW0 (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e F) :=
    Auto.SchwartzMap.memW0 _
  have hraw := aux_memW0_comp_continuousLinearEquiv hE e.symm
  convert hraw using 1
  funext x
  change F x = F (e (e.symm x))
  rw [e.apply_symm_apply]
end Auto
