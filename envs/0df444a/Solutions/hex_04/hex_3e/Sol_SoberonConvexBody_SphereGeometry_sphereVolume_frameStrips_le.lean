-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.sphereVolume_frameStrips_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:34:43.086135+00:00
-- url     : https://prove2.me/submissions/e60665e0-1678-4098-ba9f-4e188f2a4176

import Theorems.hex_ff.hex_bb.Thm_SoberonConvexBody_SphereGeometry_sphereVolume_coordinateStrip_le
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Mathlib.Tactic

section
open MeasureTheory Set SoberonConvexBody SoberonConvexBody.SphereGeometry
open scoped Pointwise

theorem aux_mp (e : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (sphereMap e) sphereVolume sphereVolume := by
  have hm : Measurable (sphereMap e) := (sphereMap e).continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have key : Ioo (0:ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' s)) = e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, _, ⟨sphereMap e u, hu, rfl⟩, ?_⟩
      simp
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨(sphereMap e).symm u, by simpa using hu, rfl⟩, ?_⟩
      apply e.injective
      simpa using h
  rw [key]
  refine (LinearIsometryEquiv.measurePreserving e).measure_preimage_emb ?_ _
  exact e.toHomeomorph.measurableEmbedding

theorem aux_odd (e : V ≃ₗᵢ[ℝ] V) (f : UnitSphere → ℝ) (h : ∀ᵐ u ∂ sphereVolume, f (sphereMap e u) = -f u) :
    (∫ u, f u ∂ sphereVolume) = 0 := by
  have h1 := (aux_mp e).integral_comp (sphereMap e).measurableEmbedding f
  rw [integral_congr_ae h, integral_neg] at h1
  linarith

theorem aux_null (i : Fin 4) : ∀ᵐ u : UnitSphere ∂ sphereVolume, (u : V) i ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  have hs : MeasurableSet {u : UnitSphere | (u : V) i = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ hs]
  have : volume (Ioo (0:ℝ) 1 • (Subtype.val '' {u : UnitSphere | (u : V) i = 0})) = 0 := by
    refine measure_mono_null (t := (coordinateKernel i : Set V)) ?_ ?_
    · rintro x ⟨r, _, y, ⟨u, hu, rfl⟩, rfl⟩
      show (r • (u : V)) i = 0
      have hu' : (u : V) i = 0 := hu
      simp [hu']
    · refine Measure.addHaar_submodule volume _ ?_
      intro h
      have : (EuclideanSpace.single i (1:ℝ) : V) ∈ coordinateKernel i := by rw [h]; trivial
      have : (EuclideanSpace.single i (1:ℝ) : V) i = 0 := this
      simp at this
  rw [this, mul_zero]
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem _root_.solution (q : Fin 4 -> V) (hq : Tensors.IsONFrame q)
    (h : Real) (hh : 0 ≤ h) :
    sphereVolume (frameStrips q h) ≤ ENNReal.ofReal (256 * h)  := by
  have hstrip : ∀ i : Fin 4, sphereVolume (coordinateStrip i h) ≤ ENNReal.ofReal (64 * h) := by
    intro i
    exact SoberonConvexBody.SphereGeometry.sphereVolume_coordinateStrip_le i h hh
  have hone : ∀ i : Fin 4, sphereVolume {u : UnitSphere | |inner ℝ (u : V) (q i)| ≤ h} ≤ ENNReal.ofReal (64 * h) := by
    intro i
    set e := hq.toIsometry with he
    have heq : e (EuclideanSpace.single i 1) = q i := by
      rw [he]
      unfold SoberonConvexBody.Tensors.IsONFrame.toIsometry
      rw [OrthonormalBasis.repr_symm_single]
      simp [SoberonConvexBody.Tensors.IsONFrame.toONBasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    have hs : MeasurableSet {u : UnitSphere | |inner ℝ (u : V) (q i)| ≤ h} :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    rw [← (aux_mp e).measure_preimage hs.nullMeasurableSet]
    refine le_of_eq_of_le (congrArg _ ?_) (hstrip i)
    ext w
    have : inner ℝ ((sphereMap e w : UnitSphere) : V) (q i) = (w : V) i := by
      rw [sphereMap_coe, ← heq, e.inner_map_map]
      simp [EuclideanSpace.inner_single_right]
    simp only [coordinateStrip, Set.mem_preimage, Set.mem_setOf_eq, this]
  unfold frameStrips
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => hone i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (256:ℝ) * h = 4 * (64 * h) by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

