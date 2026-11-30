-- Prove2me | solution 1 for Auto.mToK_eLpNorm_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:03:04.561511+00:00
-- url     : https://prove2.me/submissions/34506b79-4c2c-4389-97df-dafb93ae9b55

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_fa.hex_1f.Thm_Auto_aux_measurePreserving_mToKPoint
public import Theorems.hex_6d.hex_82.Thm_Auto_aux_eLpNorm_one_integral_slice_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n) (M : MKernel k)
    (hM : MemW0 M) :
    eLpNorm (mToK k hk M) 1 volume ≤ eLpNorm M 1 volume := by
  let G : ((RealVector k × ℝ) × RealVector (k - 1)) → ℝ :=
    M ∘ fun q => mToKPoint k hk q.1 q.2
  have hmeasure := aux_measurePreserving_mToKPoint k hk
  have hG_meas_volume : AEStronglyMeasurable G volume :=
    hM.1.aestronglyMeasurable.comp_measurePreserving hmeasure
  have hG_meas : AEStronglyMeasurable G
      (((volume : Measure (RealVector k)).prod (volume : Measure ℝ)).prod
        (volume : Measure (RealVector (k - 1)))) := by
    simpa only [Measure.volume_eq_prod] using hG_meas_volume
  have hslice := aux_eLpNorm_one_integral_slice_le
    ((volume : Measure (RealVector k)).prod (volume : Measure ℝ))
    (volume : Measure (RealVector (k - 1))) hG_meas
  have hG_norm_volume : eLpNorm G 1 volume = eLpNorm M 1 volume := by
    simpa [G, Function.comp_def] using
      (eLpNorm_comp_measurePreserving (p := (1 : ℝ≥0∞)) hM.1.aestronglyMeasurable hmeasure)
  have hG_norm : eLpNorm G 1
      (((volume : Measure (RealVector k)).prod (volume : Measure ℝ)).prod
        (volume : Measure (RealVector (k - 1)))) =
      eLpNorm M 1 ((volume : Measure (RealVector k)).prod
        (volume : Measure (RealVector k))) := by
    simpa only [Measure.volume_eq_prod] using hG_norm_volume
  change eLpNorm (mToK k hk M) 1
      ((volume : Measure (RealVector k)).prod (volume : Measure ℝ)) ≤
    eLpNorm M 1 ((volume : Measure (RealVector k)).prod (volume : Measure (RealVector k)))
  calc
    eLpNorm (mToK k hk M) 1
        ((volume : Measure (RealVector k)).prod (volume : Measure ℝ)) =
        eLpNorm (fun z : RealVector k × ℝ => ∫ p : RealVector (k - 1), G (z, p)) 1
          ((volume : Measure (RealVector k)).prod (volume : Measure ℝ)) := by
            rfl
    _ ≤ eLpNorm G 1
        (((volume : Measure (RealVector k)).prod (volume : Measure ℝ)).prod
          (volume : Measure (RealVector (k - 1)))) := hslice
    _ = eLpNorm M 1 ((volume : Measure (RealVector k)).prod
        (volume : Measure (RealVector k))) := hG_norm
end Auto
