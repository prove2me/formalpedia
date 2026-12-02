-- Prove2me | solution 1 for Besicovitch.rectifiable_of_forcesOneRectifiability_of_isometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:08.798384+00:00
-- url     : https://prove2.me/submissions/a22fc8f9-51b4-42ff-9bab-9a9e7a29ecb7

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Definitions.hex_39.hex_60.Def_Besicovitch_Rectifiability_Isometry
public import Theorems.hex_68.hex_3e.Thm_Besicovitch_lowerOneDensity_isometry_image
public import Theorems.hex_4a.hex_28.Thm_Besicovitch_IsCountablyOneRectifiable_isometry_image
public import Theorems.hex_d1.hex_76.Thm_Besicovitch_isCountablyOneRectifiable_empty
attribute [local simp] Besicovitch.isCountablyOneRectifiable_empty



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
namespace Besicovitch
theorem _root_.solution {f : X → Y}
    (hf : Isometry f) {beta : ℝ≥0∞} (hforce : ForcesOneRectifiability X beta)
    {s : Set Y} (hs : MeasurableSet s) (hsrange : s ⊆ range f)
    (hfinite : μH[1] s < ∞)
    (hdensity : ∀ᵐ x ∂μH[1].restrict s, beta ≤ lowerOneDensity s x) :
    IsCountablyOneRectifiable s := by
  have himage : f '' (f ⁻¹' s) = s := image_preimage_eq_of_subset hsrange
  have hmeasure : μH[1] (f ⁻¹' s) = μH[1] s := by
    rw [hf.hausdorffMeasure_preimage (Or.inl (by norm_num)), inter_eq_left.mpr hsrange]
  have hmap : Measure.map f (μH[1].restrict (f ⁻¹' s)) = μH[1].restrict s := by
    rw [← Measure.restrict_map hf.continuous.measurable hs,
      hf.map_hausdorffMeasure (Or.inl (by norm_num)), Measure.restrict_restrict hs,
      inter_eq_left.mpr hsrange]
  have hpre : ∀ᵐ x ∂μH[1].restrict (f ⁻¹' s),
      beta ≤ lowerOneDensity (f ⁻¹' s) x := by
    have h := ae_of_ae_map hf.continuous.measurable.aemeasurable (hmap.symm ▸ hdensity)
    filter_upwards [h] with x hx
    rwa [← himage, lowerOneDensity_isometry_image hf] at hx
  have hrect := hforce (f ⁻¹' s) (hs.preimage hf.continuous.measurable)
    (hmeasure ▸ hfinite) hpre
  simpa only [himage] using hrect.isometry_image hf
end Besicovitch
