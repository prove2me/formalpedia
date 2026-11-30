-- Prove2me | solution 1 for RGGThreshold.rb_cap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:05:12.01596+00:00
-- url     : https://prove2.me/submissions/f3c7436b-5913-4a20-97ba-00278029ec7d

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

theorem unifSphere_isProb (d : ℕ) (hd : 1 ≤ d) : IsProbabilityMeasure (unifSphere d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  constructor
  unfold unifSphere
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)

/-- The action of a linear isometry on the sphere. -/
noncomputable def rotS {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (y : Sph d) :
    Sph d :=
  ⟨A y, by simp⟩

theorem measurable_rotS {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Measurable (rotS A) :=
  (A.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable

theorem toSphere_rot {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map (rotS A) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  ext s hs
  rw [Measure.map_apply (measurable_rotS A) hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ (measurable_rotS A hs)]
  congr 1
  have h1 : ((↑) '' (rotS A ⁻¹' s) : Set (EuclideanSpace ℝ (Fin d))) =
      A ⁻¹' ((↑) '' s) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rotS A y, hy, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hAx : ‖A x‖ = 1 := by rw [← hyx]; simp
      have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hAx
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have : rotS A ⟨x, hx⟩ = y := by
        apply Subtype.ext; simp [rotS, hyx]
      show rotS A ⟨x, hx⟩ ∈ s
      rw [this]; exact hy
  have h2 : Set.Ioo (0 : ℝ) 1 • (A ⁻¹' ((↑) '' s) : Set (EuclideanSpace ℝ (Fin d))) =
      A ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_preimage]
    constructor
    · rintro ⟨c, hc, z, hz, rfl⟩
      exact ⟨c, hc, A z, hz, by simp⟩
    · rintro ⟨c, hc, z, hz, hzx⟩
      refine ⟨c, hc, A.symm z, by simpa using hz, ?_⟩
      apply A.injective; simp [hzx]
  rw [h1, h2]
  exact (A.measurePreserving.measure_preimage_equiv (f := A.toMeasurableEquiv) _)

theorem unifSphere_rot {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (rotS A) (unifSphere d) (unifSphere d) := by
  refine ⟨measurable_rotS A, ?_⟩
  unfold unifSphere
  rw [Measure.map_smul, toSphere_rot]

end RGGThreshold.RBB

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

theorem measurable_firstCoord (k : ℕ) : Measurable (firstCoord : Sph k → ℝ) := by
  unfold firstCoord
  by_cases h : 0 < k
  · simp only [h, dite_true]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, h⟩ : Fin k)).continuous.comp
      continuous_subtype_val).measurable
  · simp only [h, dite_false]; exact measurable_const

theorem firstCoord_eq_inner {d : ℕ} (hd : 0 < d) (y : Sph d) :
    firstCoord y = inner ℝ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))
      (y : EuclideanSpace ℝ (Fin d)) := by
  simp [firstCoord, hd, EuclideanSpace.inner_single_left]

theorem cap_slice {d : ℕ} (hd : 0 < d) (x : Sph d) (τ : ℝ) :
    unifSphere d {y | τ ≤ ip x y} = unifSphere d {y | τ ≤ firstCoord y} := by
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have hn : ‖(x : EuclideanSpace ℝ (Fin d))‖ = ‖e0‖ := by simp [e0]
  set A := Submodule.reflection (ℝ ∙ ((x : EuclideanSpace ℝ (Fin d)) - e0))ᗮ
  have hA : A x = e0 := Submodule.reflection_sub hn
  have hset : {y | τ ≤ ip x y} = rotS A ⁻¹' {z | τ ≤ firstCoord z} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    rw [firstCoord_eq_inner hd]
    have : inner ℝ e0 ((rotS A y : Sph d) : EuclideanSpace ℝ (Fin d)) = ip x y := by
      simp only [rotS, ip]
      rw [← hA, LinearIsometryEquiv.inner_map_map]
    rw [this]
  rw [hset]
  exact (unifSphere_rot A).measure_preimage
    (measurableSet_le measurable_const (measurable_firstCoord d)).nullMeasurableSet

end RGGThreshold.RBB

open RGGThreshold RGGThreshold.RBB RGGDetect in
theorem solution (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) :
    RGGDetect.capProb d τ = (sphMarg d).real (Set.Ici τ) := by
  have hd0 : 0 < d := by omega
  have := unifSphere_isProb d (by omega)
  have hS : MeasurableSet {q : Sph d × Sph d | τ ≤ ip q.1 q.2} := by
    apply measurableSet_le measurable_const
    exact (continuous_inner.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).measurable
  unfold capProb sphMarg
  rw [measureReal_def, measureReal_def, Measure.prod_apply hS,
    Measure.map_apply (measurable_firstCoord d) measurableSet_Ici]
  have : ∀ x : Sph d, unifSphere d (Prod.mk x ⁻¹' {q : Sph d × Sph d | τ ≤ ip q.1 q.2}) =
      unifSphere d (firstCoord ⁻¹' Set.Ici τ) := fun x => cap_slice hd0 x τ
  simp_rw [this, lintegral_const, measure_univ, mul_one]
