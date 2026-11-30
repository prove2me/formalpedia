-- Prove2me | solution 1 for Auto.aux_eLpNorm_one_singlyCancellativeSliceKernel_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:36:06.987659+00:00
-- url     : https://prove2.me/submissions/4e8312c6-976c-4de3-897e-cd8b630adf0f

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_6d.hex_82.Thm_Auto_aux_eLpNorm_one_integral_slice_le
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (rho : KKernel k) (hrho : MemW0 rho) :
    eLpNorm (aux_singlyCancellativeSliceKernel k rho) 1 volume ≤
      eLpNorm rho 1 volume := by
  have hmeas : AEStronglyMeasurable (fun uv : RealVector k × ℝ => |rho uv|) volume :=
    (aux_memW0_abs hrho).aux_continuous.aestronglyMeasurable
  have hslice := aux_eLpNorm_one_integral_slice_le
    (volume : Measure (RealVector k)) (volume : Measure ℝ)
    (f := fun uv : RealVector k × ℝ => |rho uv|)
    (by simpa only [Measure.volume_eq_prod] using hmeas)
  change eLpNorm (fun u : RealVector k => ∫ q : ℝ, |rho (u, q)|) 1 volume ≤
    eLpNorm rho 1 volume
  have habs : eLpNorm (fun uv : RealVector k × ℝ => |rho uv|) 1
      ((volume : Measure (RealVector k)).prod volume) =
      eLpNorm rho 1 ((volume : Measure (RealVector k)).prod volume) := by
    apply eLpNorm_congr_norm_ae
    filter_upwards [] with uv
    simp
  simpa only [Measure.volume_eq_prod, habs] using hslice
end Auto
