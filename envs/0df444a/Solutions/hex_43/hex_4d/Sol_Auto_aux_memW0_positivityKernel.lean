-- Prove2me | solution 1 for Auto.aux_memW0_positivityKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:51:24.775697+00:00
-- url     : https://prove2.me/submissions/88948b37-af3f-40f3-a7f9-69e7b6711358

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_0f.hex_17.Thm_Auto_aux_memW0_integral_slice_of_addHaar
public import Theorems.hex_01.hex_ba.Thm_Auto_aux_positivityKernelShear_apply
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin (k + 1)) :
    MemW0 (positivityKernel k rho phi i) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (k + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure ((RealVector k × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (((RealVector k × ℝ) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector (k + 1) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let G : ((RealVector k × ℝ) × ℝ) → ℝ := fun p => rho p.1 * phi p.2
  have hG : MemW0 G := by
    simpa [G] using hrho.aux_mul_prod hphi
  let H : (((RealVector k × ℝ) × ℝ) × ℝ) → ℝ := fun p => G p.1 * phi p.2
  have hH : MemW0 H := by
    simpa [H] using hG.aux_mul_prod hphi
  have hHs : MemW0 (H ∘ aux_positivityKernelShear k i) :=
    aux_memW0_comp_continuousLinearEquiv hH (aux_positivityKernelShear k i)
  have hI := aux_memW0_integral_slice_of_addHaar hHs
  change MemW0 (fun u : RealVector (k + 1) × ℝ => ∫ q : ℝ,
    rho (eraseVector i u.1, u.2 - q) * phi (u.1 i + q) * phi q)
  simpa [H, G, Function.comp_def, aux_positivityKernelShear_apply] using hI
end Auto
