-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.sphereMap_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:58:04.350249+00:00
-- url     : https://prove2.me/submissions/98e87c5f-aafe-43bc-9d71-57d669a27bf1

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero


section
noncomputable section
namespace SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
private theorem cone_preimage (e : V ≃ₗᵢ[Real] V) (s : Set UnitSphere) :
    Ioo (0 : Real) 1 • ((Subtype.val : UnitSphere -> V) ''
      ((sphereMap e) ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : Real) 1 • ((Subtype.val : UnitSphere -> V) '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨r, hr, e (u : V), ?_, ?_⟩
    · exact ⟨sphereMap e u, hu, rfl⟩
    · simp
  · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, hx⟩
    refine ⟨r, hr, e.symm (u : V), ?_, ?_⟩
    · refine ⟨(sphereMap e).symm u, ?_, rfl⟩
      simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hu
    · apply e.injective
      simpa using hx
end SoberonConvexBody.SphereGeometry
end
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (e : V ≃ₗᵢ[Real] V) :
    MeasurePreserving (sphereMap e) sphereVolume sphereVolume := by
  have hm : Measurable (sphereMap e) := (sphereMap e).continuous.measurable
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs]
  change (volume : Measure V).toSphere ((sphereMap e) ⁻¹' s) =
    (volume : Measure V).toSphere s
  rw [Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
    cone_preimage]
  congr 1
  calc
    (volume : Measure V) (e ⁻¹'
        (Ioo (0 : Real) 1 • ((Subtype.val : UnitSphere -> V) '' s))) =
        (Measure.map e volume)
          (Ioo (0 : Real) 1 • ((Subtype.val : UnitSphere -> V) '' s)) :=
      (e.toMeasurableEquiv.map_apply _).symm
    _ = (volume : Measure V)
        (Ioo (0 : Real) 1 • ((Subtype.val : UnitSphere -> V) '' s)) := by
      rw [e.measurePreserving.map_eq]
end SoberonConvexBody.SphereGeometry
