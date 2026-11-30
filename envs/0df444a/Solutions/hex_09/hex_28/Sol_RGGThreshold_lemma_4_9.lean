-- Prove2me | solution 1 for RGGThreshold.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:40.272521+00:00
-- url     : https://prove2.me/submissions/161ebd7c-b7cd-4b7d-9b08-2363a60211ad

import Mathlib
import Definitions.hex_35.hex_74.Def_RGGThreshold_gsCoord
import Definitions.hex_0f.hex_b8.Def_RGGThreshold_sphCDF
import Definitions.hex_11.hex_65.Def_RGGThreshold_setupStar

open MeasureTheory

namespace RGGThreshold

noncomputable def sphMarg (m : ℕ) : Measure ℝ :=
  (RGGDetect.unifSphere m).map firstCoord

instance sphMarg.instIsFiniteMeasure (m : ℕ) : IsFiniteMeasure (sphMarg m) := by
  unfold sphMarg; infer_instance

end RGGThreshold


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

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def nrmF {m : ℕ} (z : V (m + 1)) : V (m + 1) :=
  if z = 0 then EuclideanSpace.single 0 1 else ‖z‖⁻¹ • z

theorem norm_nrmF {m : ℕ} (z : V (m + 1)) : ‖nrmF z‖ = 1 := by
  unfold nrmF
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

noncomputable def nrm {m : ℕ} (z : V (m + 1)) : Sph (m + 1) :=
  ⟨nrmF z, by simpa using norm_nrmF z⟩

theorem measurable_nrm (m : ℕ) : Measurable (nrm : V (m + 1) → Sph (m + 1)) := by
  apply Measurable.subtype_mk
  unfold nrmF
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_norm.inv).smul measurable_id

noncomputable def tl {m : ℕ} (x : V (m + 2)) : V (m + 1) :=
  WithLp.toLp 2 (fun j : Fin (m + 1) => x j.succ)

theorem measurable_tl (m : ℕ) : Measurable (tl : V (m + 2) → V (m + 1)) := by
  unfold tl
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp (PiLp.continuous_ofLp 2 _).measurable)

noncomputable def Xi {m : ℕ} (x : V (m + 2)) : ℝ × V (m + 1) := (x 0, tl x)

theorem Xi_mp (m : ℕ) : MeasurePreserving (Xi (m := m)) volume (volume.prod volume) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (m + 2))
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => (volume : Measure ℝ)) 0
  have h3 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin (m + 1) → ℝ)))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (V (m + 1)))) :=
    (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin (m + 1)))
  have := h3.comp (h2.comp h1)
  convert this using 1
  · rfl
  · funext x
    simp only [Function.comp_apply, Prod.map_apply, id_eq, Xi, tl]
    rfl

theorem polar_slice (m : ℕ) {B : Set (Sph (m + 1))} (hB : MeasurableSet B) {R : Set ℝ}
    (hR : MeasurableSet R) :
    (volume : Measure (V (m + 1))) {z | z ≠ 0 ∧ ‖z‖ ∈ R ∧ nrm z ∈ B} =
      (volume : Measure (V (m + 1))).toSphere B *
        Measure.volumeIoiPow (Module.finrank ℝ (V (m + 1)) - 1) (Subtype.val ⁻¹' R) := by
  set H := homeomorphUnitSphereProd (V (m + 1))
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (V (m + 1)))
  have hX : MeasurableSet (B ×ˢ (Subtype.val ⁻¹' R : Set (Set.Ioi (0 : ℝ)))) :=
    hB.prod (measurable_subtype_coe hR)
  rw [← Measure.prod_prod, ← hmp.measure_preimage hX.nullMeasurableSet,
    comap_subtype_coe_apply (measurableSet_singleton _).compl]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, Set.mem_prod]
  constructor
  · rintro ⟨hz, hzR, hzB⟩
    refine ⟨⟨z, hz⟩, ⟨?_, ?_⟩, rfl⟩
    · have : (H ⟨z, hz⟩).1 = nrm z := by
        apply Subtype.ext
        simp [H, nrm, nrmF, hz, homeomorphUnitSphereProd]
      rw [this]; exact hzB
    · simpa [H, homeomorphUnitSphereProd] using hzR
  · rintro ⟨⟨w, hw⟩, ⟨h1, h2⟩, rfl⟩
    have hw' : w ≠ 0 := hw
    refine ⟨hw', ?_, ?_⟩
    · simpa [H, homeomorphUnitSphereProd] using h2
    · have : (H ⟨w, hw⟩).1 = nrm w := by
        apply Subtype.ext
        simp [H, nrm, nrmF, hw', homeomorphUnitSphereProd]
      rw [← this]; exact h1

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
theorem rbb_cap (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) :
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

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

theorem cone_pred {d : ℕ} (P : V d → Prop) :
    Set.Ioo (0 : ℝ) 1 • ((↑) '' {y : Sph d | P (y : V d)} : Set (V d)) =
      {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ P (‖x‖⁻¹ • x)} := by
  ext x
  simp only [Set.mem_smul, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨c, ⟨hc0, hc1⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hy1 : ‖(y : V d)‖ = 1 := by simp
    have hn : ‖c • (y : V d)‖ = c := by rw [norm_smul, hy1, Real.norm_eq_abs, abs_of_pos hc0, mul_one]
    refine ⟨by rw [hn]; exact hc0, by rw [hn]; exact hc1, ?_⟩
    rw [hn, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]; exact hy
  · rintro ⟨h0, h1, hP⟩
    refine ⟨‖x‖, ⟨h0, h1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, hP, rfl⟩, ?_⟩
    · simp [norm_smul, h0.ne']
    · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

theorem nrm_smul_pos {m : ℕ} (z : V (m + 1)) {c : ℝ} (hc : 0 < c) : nrm (c • z) = nrm z := by
  apply Subtype.ext
  simp only [nrm, nrmF]
  by_cases hz : z = 0
  · simp [hz]
  · have : c • z ≠ 0 := smul_ne_zero hc.ne' hz
    rw [if_neg this, if_neg hz, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem tl_smul {m : ℕ} (c : ℝ) (x : V (m + 2)) : tl (c • x) = c • tl x := by
  ext j; simp [tl]

theorem norm_sq_split {m : ℕ} (x : V (m + 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖tl x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [tl]

theorem firstCoord_val {m : ℕ} (y : Sph (m + 2)) : firstCoord y = (y : V (m + 2)) 0 := by
  simp [firstCoord]

def radSet (A : Set ℝ) (a : ℝ) : Set ℝ :=
  {r | 0 < a ^ 2 + r ^ 2 ∧ a ^ 2 + r ^ 2 < 1 ∧ a / Real.sqrt (a ^ 2 + r ^ 2) ∈ A}

theorem measurableSet_radSet {A : Set ℝ} (hA : MeasurableSet A) (a : ℝ) :
    MeasurableSet (radSet A a) := by
  unfold radSet
  have hm : Measurable fun r : ℝ => a ^ 2 + r ^ 2 := by fun_prop
  refine (measurableSet_lt measurable_const hm).inter ((measurableSet_lt hm measurable_const).inter ?_)
  exact hA.preimage (by fun_prop)

noncomputable def PhiA (m : ℕ) (A : Set ℝ) : ENNReal :=
  ∫⁻ a, Measure.volumeIoiPow (Module.finrank ℝ (V (m + 1)) - 1) (Subtype.val ⁻¹' radSet A a)

theorem key_cone (m : ℕ) {A : Set ℝ} (hA : MeasurableSet A) {B : Set (Sph (m + 1))}
    (hB : MeasurableSet B) :
    (volume : Measure (V (m + 2))).toSphere {y | firstCoord y ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} =
      (m + 2 : ℕ) * ((volume : Measure (V (m + 1))).toSphere B * PhiA m A) := by
  have hS : MeasurableSet {y : Sph (m + 2) | firstCoord y ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} :=
    ((measurable_firstCoord _) hA).inter
      ((measurable_nrm m).comp ((measurable_tl m).comp measurable_subtype_coe) hB)
  rw [Measure.toSphere_apply' _ hS, finrank_euclideanSpace_fin]
  congr 1
  have hset : {y : Sph (m + 2) | firstCoord y ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} =
      {y : Sph (m + 2) | (y : V (m + 2)) 0 ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} := by
    ext y; simp [firstCoord_val]
  rw [hset, cone_pred (d := m + 2) (fun v : V (m + 2) => v 0 ∈ A ∧ nrm (tl v) ∈ B)]
  set C' : Set (ℝ × V (m + 1)) :=
    {p | 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧
      p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) ∈ A ∧ nrm p.2 ∈ B} with hC'
  have hpre : {x : V (m + 2) | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧
      ((‖x‖⁻¹ • x) 0 ∈ A ∧ nrm (tl (‖x‖⁻¹ • x)) ∈ B)} = Xi ⁻¹' C' := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hC', Xi]
    have hsq := norm_sq_split x
    have hnx : Real.sqrt (x 0 ^ 2 + ‖tl x‖ ^ 2) = ‖x‖ := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnx, ← hsq]
    constructor
    · rintro ⟨h0, h1, hA', hB'⟩
      refine ⟨by positivity, by nlinarith [norm_nonneg x], ?_, ?_⟩
      · simpa [div_eq_inv_mul] using hA'
      · rwa [tl_smul, nrm_smul_pos _ (inv_pos.mpr h0)] at hB'
    · rintro ⟨h0, h1, hA', hB'⟩
      have hx0 : 0 < ‖x‖ := by
        rcases (norm_nonneg x).lt_or_eq with h | h
        · exact h
        · rw [← h] at h0; simp at h0
      refine ⟨hx0, by nlinarith [norm_nonneg x], ?_, ?_⟩
      · simpa [div_eq_inv_mul] using hA'
      · rwa [tl_smul, nrm_smul_pos _ (inv_pos.mpr hx0)]
  have hC'm : MeasurableSet C' := by
    have hq : Measurable fun p : ℝ × V (m + 1) => p.1 ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
    refine (measurableSet_lt measurable_const hq).inter ((measurableSet_lt hq measurable_const).inter
      ((hA.preimage ?_).inter ((measurable_nrm m).comp measurable_snd hB)))
    exact measurable_fst.div (Real.continuous_sqrt.measurable.comp hq)
  rw [hpre, (Xi_mp m).measure_preimage hC'm.nullMeasurableSet, Measure.prod_apply hC'm, PhiA,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  · congr 1
    funext a
    have hslice : Prod.mk a ⁻¹' C' =ᵐ[volume] {z : V (m + 1) | z ≠ 0 ∧ ‖z‖ ∈ radSet A a ∧ nrm z ∈ B} := by
      have h0 : (volume : Measure (V (m + 1))) {0} = 0 := measure_singleton 0
      have : ∀ᵐ z ∂(volume : Measure (V (m + 1))), z ≠ 0 := by
        rw [ae_iff]; simpa using h0
      filter_upwards [this] with z hz
      simp only [Set.mem_preimage, hC', Set.mem_setOf_eq, radSet, eq_iff_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨hz, ⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨_, ⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
    rw [measure_congr hslice, polar_slice m hB (measurableSet_radSet hA a)]

theorem ks (m : ℕ) :
    (unifSphere (m + 2)).map (fun y : Sph (m + 2) => (firstCoord y, nrm (tl (y : V (m + 2))))) =
      (sphMarg (m + 2)).prod (unifSphere (m + 1)) := by
  have hπ : Measurable (fun y : Sph (m + 2) => (firstCoord y, nrm (tl (y : V (m + 2))))) :=
    (measurable_firstCoord _).prodMk ((measurable_nrm m).comp ((measurable_tl m).comp
      measurable_subtype_coe))
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply hπ (hA.prod hB)]
  have hpre : (fun y : Sph (m + 2) => (firstCoord y, nrm (tl (y : V (m + 2))))) ⁻¹' (A ×ˢ B) =
      {y | firstCoord y ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} := by
    ext y; simp
  have hA' : firstCoord ⁻¹' A = {y : Sph (m + 2) | firstCoord y ∈ A ∧
      nrm (tl (y : V (m + 2))) ∈ (Set.univ : Set (Sph (m + 1)))} := by
    ext y; simp
  rw [hpre, sphMarg, Measure.map_apply (measurable_firstCoord _) hA, hA']
  unfold unifSphere
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [key_cone m hA hB, key_cone m hA MeasurableSet.univ]
  set σ1 := (volume : Measure (V (m + 1))).toSphere
  have hne0 : σ1 Set.univ ≠ 0 := fun h =>
    (Measure.toSphere_ne_zero (volume : Measure (V (m + 1)))) (Measure.measure_univ_eq_zero.mp h)
  have hnt : σ1 Set.univ ≠ ⊤ := measure_ne_top _ _
  have hc : σ1 Set.univ * (σ1 Set.univ)⁻¹ = 1 := ENNReal.mul_inv_cancel hne0 hnt
  calc _ = (volume.toSphere Set.univ)⁻¹ * (↑(m + 2) * (σ1 B * PhiA m A)) *
        (σ1 Set.univ * (σ1 Set.univ)⁻¹) := by rw [hc, mul_one]
    _ = _ := by ring

end RGGThreshold.RBB

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

noncomputable def tc {D : ℕ} (y : V D) (k : ℕ) : ℝ :=
  (if h : k < D then y ⟨k, h⟩ else 0) /
    Real.sqrt (1 - ∑ l : Fin D, if l.val < k then y l ^ 2 else 0)

theorem measurable_tc (D k : ℕ) : Measurable fun v : V D => tc v k := by
  unfold tc
  have hc : ∀ l : Fin D, Measurable fun v : V D => v l :=
    fun l => (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable
  refine Measurable.div ?_ (Real.continuous_sqrt.measurable.comp
    (measurable_const.sub (Finset.measurable_sum _ fun l _ => ?_)))
  · by_cases h : k < D
    · simp only [h, dite_true]; exact hc _
    · simp only [h, dite_false]; exact measurable_const
  · by_cases h : l.val < k
    · simp only [h, if_true]; exact (hc l).pow_const 2
    · simp only [h, if_false]; exact measurable_const

theorem tc_zero {D : ℕ} (hD : 0 < D) (y : V D) : tc y 0 = y ⟨0, hD⟩ := by
  simp [tc, hD]

theorem tc_succ {m : ℕ} (y : V (m + 2)) (hy : ‖y‖ = 1) (hz : tl y ≠ 0) (k : ℕ) :
    tc y (k + 1) = tc (nrmF (tl y)) k := by
  set s := ‖tl y‖ with hs
  have hs0 : 0 < s := norm_pos_iff.mpr hz
  have hsq : s ^ 2 = 1 - y 0 ^ 2 := by
    have := norm_sq_split y; rw [hy] at this; linarith
  have hn : nrmF (tl y) = s⁻¹ • tl y := by simp [nrmF, hz, hs]
  rw [hn]
  simp only [tc]
  set T := ∑ l : Fin (m + 1), (if l.val < k then (y l.succ) ^ 2 else 0) with hT
  have hsum1 : (∑ l : Fin (m + 2), if l.val < k + 1 then y l ^ 2 else 0) = y 0 ^ 2 + T := by
    rw [Fin.sum_univ_succ]
    simp [hT, Fin.val_succ]
  have hsum2 : (∑ l : Fin (m + 1), if l.val < k then ((s⁻¹ • tl y) l) ^ 2 else 0) = s⁻¹ ^ 2 * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [tl, mul_pow]
  rw [hsum1, hsum2]
  have hnum : (if h : k < m + 1 then (s⁻¹ • tl y) ⟨k, h⟩ else 0) =
      s⁻¹ * (if h : k + 1 < m + 2 then y ⟨k + 1, h⟩ else 0) := by
    by_cases h : k < m + 1
    · have h' : k + 1 < m + 2 := by omega
      simp only [h, h', dite_true]
      simp [tl]
    · have h' : ¬ k + 1 < m + 2 := by omega
      simp [h, h']
  rw [hnum]
  have h1 : 1 - s⁻¹ ^ 2 * T = s⁻¹ ^ 2 * (1 - y 0 ^ 2 - T) := by
    rw [← hsq]; field_simp
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_div_mul_left _ _
    (inv_ne_zero hs0.ne'), sub_sub]

theorem tl_eq_zero_iff_mem_span {m : ℕ} (x : V (m + 2)) (hx : tl x = 0) :
    x = x 0 • (EuclideanSpace.single 0 1 : V (m + 2)) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · have : x i.succ = tl x i := by simp [tl]
    rw [this, hx]; simp

theorem null_tl_zero (m : ℕ) : unifSphere (m + 2) {y | tl (y : V (m + 2)) = 0} = 0 := by
  have hS : MeasurableSet {y : Sph (m + 2) | tl (y : V (m + 2)) = 0} :=
    (measurableSet_singleton 0).preimage ((measurable_tl m).comp measurable_subtype_coe)
  unfold unifSphere
  rw [Measure.smul_apply, Measure.toSphere_apply' _ hS]
  set W : Submodule ℝ (V (m + 2)) := ℝ ∙ (EuclideanSpace.single 0 1 : V (m + 2))
  have hW : W ≠ ⊤ := by
    intro h
    have : (EuclideanSpace.single 1 1 : V (m + 2)) ∈ W := h ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    have := congrArg (fun v : V (m + 2) => v 1) hc
    simp at this
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' {y : Sph (m + 2) | tl (y : V (m + 2)) = 0} : Set (V (m + 2)))
      ⊆ (W : Set (V (m + 2))) := by
    have := cone_pred (d := m + 2) (fun v => tl v = 0)
    rw [this]
    rintro x ⟨h0, _, hx⟩
    rw [tl_smul, smul_eq_zero] at hx
    rcases hx with hx | hx
    · exact absurd hx (inv_ne_zero h0.ne')
    · rw [tl_eq_zero_iff_mem_span x hx]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have : (volume : Measure (V (m + 2))) (Set.Ioo (0 : ℝ) 1 •
      ((↑) '' {y : Sph (m + 2) | tl (y : V (m + 2)) = 0} : Set (V (m + 2)))) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule _ W hW)
  rw [this]; simp

theorem seq_decomp : ∀ (j m : ℕ), j ≤ m →
    (unifSphere (m + 1)).map (fun y : Sph (m + 1) => fun k : Fin j => tc (y : V (m + 1)) k) =
      Measure.pi (fun k : Fin j => sphMarg (m + 1 - k)) := by
  intro j
  induction j with
  | zero =>
    intro m _
    have := unifSphere_isProb (m + 1) (by omega)
    ext s hs
    rw [Measure.map_apply (measurable_pi_iff.2 fun k => k.elim0) hs]
    rcases s.eq_empty_or_nonempty with h | ⟨f, hf⟩
    · simp [h]
    · have : s = Set.univ := by
        ext g; simp only [Set.mem_univ, iff_true]
        have : g = f := funext fun k => k.elim0
        rw [this]; exact hf
      subst this
      simp [Measure.pi_univ]
  | succ j ih =>
    intro m hjm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hP := unifSphere_isProb (m' + 2) (by omega)
    set π : Sph (m' + 2) → ℝ × Sph (m' + 1) := fun y => (firstCoord y, nrm (tl (y : V (m' + 2))))
    have hπ : Measurable π :=
      (measurable_firstCoord _).prodMk ((measurable_nrm m').comp ((measurable_tl m').comp
        measurable_subtype_coe))
    set Fj : Sph (m' + 1) → (Fin j → ℝ) := fun w k => tc (w : V (m' + 1)) k
    have hFj : Measurable Fj := measurable_pi_iff.2 fun k =>
      (measurable_tc _ _).comp measurable_subtype_coe
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0
    set G : ℝ × Sph (m' + 1) → (Fin (j + 1) → ℝ) := fun p => e.symm (p.1, Fj p.2)
    have hG : Measurable G := e.symm.measurable.comp (measurable_fst.prodMk (hFj.comp measurable_snd))
    have hae : (fun y : Sph (m' + 2) => fun k : Fin (j + 1) => tc (y : V (m' + 2)) k)
        =ᵐ[unifSphere (m' + 2)] G ∘ π := by
      have : ∀ᵐ y ∂(unifSphere (m' + 2)), tl ((y : Sph (m' + 2)) : V (m' + 2)) ≠ 0 := by
        rw [ae_iff]; simpa using null_tl_zero m'
      filter_upwards [this] with y hy
      funext k
      simp only [Function.comp_apply, G, π, Fj, e]
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, tc_zero, firstCoord]
      · simp only [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, MeasurableEquiv.symm_mk,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.symm_symm, Fin.insertNth_zero',
          Fin.cons_succ, Fin.val_succ]
        exact tc_succ _ (by simp) hy i
    rw [Measure.map_congr hae, ← Measure.map_map hG hπ]
    have hks := ks m'
    rw [hks]
    have h2 : ((sphMarg (m' + 2)).prod (unifSphere (m' + 1))).map G =
        ((sphMarg (m' + 2)).prod ((unifSphere (m' + 1)).map Fj)).map e.symm := by
      calc ((sphMarg (m' + 2)).prod (unifSphere (m' + 1))).map G
          = (((sphMarg (m' + 2)).prod (unifSphere (m' + 1))).map (Prod.map id Fj)).map e.symm := by
            rw [Measure.map_map e.symm.measurable (measurable_id.prodMap hFj)]; rfl
        _ = _ := by rw [← Measure.map_prod_map _ _ measurable_id hFj, Measure.map_id]
    rw [h2, ih m' (by omega)]
    have hmp := (measurePreserving_piFinSuccAbove
      (fun k : Fin (j + 1) => sphMarg (m' + 1 + 1 - k)) 0).symm
    have h0 : sphMarg (m' + 1 + 1 - ((0 : Fin (j + 1)) : ℕ)) = sphMarg (m' + 2) := by simp
    have hs : (fun k : Fin j => sphMarg (m' + 1 + 1 - (((0 : Fin (j + 1)).succAbove k : Fin (j + 1)) : ℕ)))
        = fun k : Fin j => sphMarg (m' + 1 - (k : ℕ)) := by
      funext k
      simp only [Fin.succAbove_zero, Fin.val_succ]
      congr 1; omega
    rw [h0, hs] at hmp
    exact hmp.map_eq

end RGGThreshold.RBB

open MeasureTheory

namespace RGGThreshold.RBL

open RGGDetect InnerProductSpace RGGThreshold.RBB

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem gs_congr {n d : ℕ} (f g : Fin n → E d) (k : Fin n) :
    (∀ j ≤ k, f j = g j) → gramSchmidt ℝ f k = gramSchmidt ℝ g k := by
  refine WellFoundedLT.induction
    (motive := fun k => (∀ j ≤ k, f j = g j) → gramSchmidt ℝ f k = gramSchmidt ℝ g k) k ?_
  intro k ih h
  rw [gramSchmidt_def, gramSchmidt_def ℝ g, h k le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_Iio.1 hj
  rw [ih j hj' (fun l hl => h l (hl.trans hj'.le))]

theorem gsN_congr {n d : ℕ} (f g : Fin n → E d) (k : Fin n) (h : ∀ j ≤ k, f j = g j) :
    gramSchmidtNormed ℝ f k = gramSchmidtNormed ℝ g k := by
  unfold gramSchmidtNormed; rw [gs_congr f g k h]

theorem measurable_gs {n d : ℕ} (k : Fin n) :
    Measurable (fun f : Fin n → E d => gramSchmidt ℝ f k) := by
  refine WellFoundedLT.induction
    (motive := fun k => Measurable (fun f : Fin n → E d => gramSchmidt ℝ f k)) k ?_
  intro k ih
  have : (fun f : Fin n → E d => gramSchmidt ℝ f k) = fun f => f k - ∑ j ∈ Finset.Iio k,
      ((inner ℝ (gramSchmidt ℝ f j) (f k) / (‖gramSchmidt ℝ f j‖ ^ 2 : ℝ)) • gramSchmidt ℝ f j) := by
    funext f
    rw [gramSchmidt_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.starProjection_singleton]
    rfl
  rw [this]
  refine (measurable_pi_apply k).sub (Finset.measurable_sum _ fun j hj => ?_)
  have hj := ih j (Finset.mem_Iio.1 hj)
  exact ((hj.inner (measurable_pi_apply k)).div (hj.norm.pow_const 2)).smul hj

theorem measurable_gsN {n d : ℕ} (k : Fin n) :
    Measurable (fun f : Fin n → E d => gramSchmidtNormed ℝ f k) := by
  have h := measurable_gs (d := d) k
  have : (fun f : Fin n → E d => gramSchmidtNormed ℝ f k) =
      fun f => (‖gramSchmidt ℝ f k‖⁻¹ : ℝ) • gramSchmidt ℝ f k := by
    funext f; rfl
  rw [this]
  exact (h.norm.inv).smul h

theorem measurable_coeCfg {n d : ℕ} : Measurable (fun x : Config n d => fun k => (x k : E d)) :=
  measurable_pi_lambda _ fun k => measurable_subtype_coe.comp (measurable_pi_apply k)

theorem measurable_gsCoord {n d : ℕ} (i k : Fin n) :
    Measurable (fun x : Config n d => gsCoord x i k) := by
  unfold gsCoord
  exact (measurable_subtype_coe.comp (measurable_pi_apply i)).inner
    ((measurable_gsN k).comp measurable_coeCfg)

theorem measurable_proj {d m : ℕ} (hmd : m ≤ d) :
    Measurable (fun y : Sph d => fun k : Fin m => (y : E d) ⟨k.val, lt_of_lt_of_le k.isLt hmd⟩) :=
  measurable_pi_lambda _ fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, lt_of_lt_of_le k.isLt hmd⟩ : Fin d)).continuous.measurable.comp
      measurable_subtype_coe

theorem rot_proj {d m : ℕ} (hmd : m ≤ d) (e : Fin m → E d) (he : Orthonormal ℝ e)
    (B : Set (Fin m → ℝ)) (hB : MeasurableSet B) :
    unifSphere d {y | (fun k => inner ℝ (y : E d) (e k)) ∈ B} =
      unifSphere d {y | (fun k : Fin m => (y : E d) ⟨k.val, lt_of_lt_of_le k.isLt hmd⟩) ∈ B} := by
  classical
  let v : Fin d → E d := fun j => if h : j.val < m then e ⟨j.val, h⟩ else 0
  let s : Set (Fin d) := {j | j.val < m}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    have : s.domRestrict v = e ∘ (fun j : s => (⟨j.1.val, j.2⟩ : Fin m)) := by
      funext j
      have hj : j.1.val < m := j.2
      simp [Set.domRestrict, v, hj]
    rw [this]
    refine he.comp _ (fun j1 j2 h => Subtype.ext (Fin.ext ?_))
    simpa using congrArg Fin.val h
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let A : E d ≃ₗᵢ[ℝ] E d := b.repr
  have hset : {y : Sph d | (fun k => inner ℝ (y : E d) (e k)) ∈ B} =
      rotS A ⁻¹' {y | (fun k : Fin m => (y : E d) ⟨k.val, lt_of_lt_of_le k.isLt hmd⟩) ∈ B} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    have : (fun k : Fin m => ((rotS A y : Sph d) : E d) ⟨k.val, lt_of_lt_of_le k.isLt hmd⟩) =
        fun k => inner ℝ (y : E d) (e k) := by
      funext k
      have hk : (⟨k.val, lt_of_lt_of_le k.isLt hmd⟩ : Fin d) ∈ s := k.isLt
      simp only [rotS, A, OrthonormalBasis.repr_apply_apply]
      rw [hb _ hk]
      simp [v, real_inner_comm]
    rw [this]
  rw [hset, (unifSphere_rot A).measure_preimage]
  exact (hB.preimage (measurable_proj hmd)).nullMeasurableSet

end RGGThreshold.RBL

open MeasureTheory

namespace RGGThreshold.RBL

open RGGDetect RGGThreshold.RBB

section Alg

noncomputable def Ssum {D : ℕ} (y : V D) (k : ℕ) : ℝ := ∑ l : Fin D, if l.val < k then y l ^ 2 else 0

noncomputable def co {D : ℕ} (y : V D) (k : ℕ) : ℝ := if h : k < D then y ⟨k, h⟩ else 0

theorem tc_eq {D : ℕ} (y : V D) (k : ℕ) : tc y k = co y k / Real.sqrt (1 - Ssum y k) := rfl

theorem Ssum_zero {D : ℕ} (y : V D) : Ssum y 0 = 0 := by simp [Ssum]

theorem Ssum_succ {D : ℕ} (y : V D) (k : ℕ) : Ssum y (k + 1) = Ssum y k + co y k ^ 2 := by
  unfold Ssum co
  by_cases h : k < D
  · have : ∀ l : Fin D, (if l.val < k + 1 then y l ^ 2 else 0) =
        (if l.val < k then y l ^ 2 else 0) + (if l = ⟨k, h⟩ then y l ^ 2 else 0) := by
      intro l
      by_cases h1 : l.val < k
      · have h2 : l ≠ ⟨k, h⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
        rw [if_pos (by omega), if_pos h1, if_neg h2, add_zero]
      · by_cases h3 : l.val = k
        · have h2 : l = ⟨k, h⟩ := Fin.ext h3
          rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
        · have h2 : l ≠ ⟨k, h⟩ := fun e => h3 (by rw [e])
          rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [h]
  · rw [dif_neg h]
    have : ∀ l : Fin D, (if l.val < k + 1 then y l ^ 2 else 0) = (if l.val < k then y l ^ 2 else 0) := by
      intro l; rw [if_pos (by omega), if_pos (by omega)]
    rw [Finset.sum_congr rfl fun l _ => this l]; ring

theorem Ssum_le {D : ℕ} (y : V D) (hy : ‖y‖ = 1) (k : ℕ) : Ssum y k ≤ 1 := by
  have h1 : ‖y‖ ^ 2 = ∑ l : Fin D, y l ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hy, one_pow] at h1
  rw [h1]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

theorem Pp_eq {D : ℕ} (y : V D) (hy : ‖y‖ = 1) :
    ∀ k, ∏ l ∈ Finset.range k, Real.sqrt (1 - tc y l ^ 2) = Real.sqrt (1 - Ssum y k) := by
  intro k
  induction k with
  | zero => simp [Ssum_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Ssum_succ, tc_eq]
    have h1 := Ssum_le y hy k
    have hle := Ssum_le y hy (k + 1)
    rw [Ssum_succ] at hle
    have ha0 : 0 ≤ 1 - Ssum y k := sub_nonneg.mpr h1
    rcases ha0.lt_or_eq with hpos | hz
    · have hne : 1 - Ssum y k ≠ 0 := hpos.ne'
      rw [← Real.sqrt_mul ha0, div_pow, Real.sq_sqrt ha0]
      congr 1
      field_simp
      ring
    · have hS : Ssum y k = 1 := by linarith
      have hc : co y k = 0 := by
        have : co y k ^ 2 ≤ 0 := by linarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
      rw [hS, hc]; simp

theorem tP {D : ℕ} (y : V D) (hy : ‖y‖ = 1) (k : ℕ) :
    tc y k * Real.sqrt (1 - Ssum y k) = co y k := by
  rw [tc_eq]
  have hle := Ssum_le y hy (k + 1)
  rw [Ssum_succ] at hle
  have ha0 : 0 ≤ 1 - Ssum y k := by have := Ssum_le y hy k; linarith
  rcases ha0.lt_or_eq with hpos | hz
  · exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
  · have hc : co y k = 0 := by
      have : co y k ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
    rw [hc]; simp

theorem sum_fin_ite (n k : ℕ) (hk : k ≤ n) (g : ℕ → ℝ) :
    ∑ l : Fin n, (if l.val < k then g l.val else 0) = ∑ l ∈ Finset.range k, g l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < k then g l else 0), ← Finset.sum_filter]
  congr 1
  ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega

end Alg

noncomputable def ext0 {c : ℕ} (s : Fin c → ℝ) (l : ℕ) : ℝ := if h : l < c then s ⟨l, h⟩ else 0

noncomputable def Psi {c : ℕ} (s : Fin c → ℝ) : Fin c → ℝ :=
  fun k => s k * ∏ l ∈ Finset.range k.val, Real.sqrt (1 - ext0 s l ^ 2)

theorem measurable_ext0 (c l : ℕ) : Measurable (fun s : Fin c → ℝ => ext0 s l) := by
  unfold ext0
  by_cases h : l < c
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

theorem measurable_Psi (c : ℕ) : Measurable (Psi (c := c)) := by
  refine measurable_pi_lambda _ fun k => ?_
  exact (measurable_pi_apply k).mul (Finset.measurable_prod _ fun l _ =>
    Real.continuous_sqrt.measurable.comp (measurable_const.sub ((measurable_ext0 c l).pow_const 2)))

theorem Psi_tc {c D : ℕ} (hcD : c ≤ D) (y : V D) (hy : ‖y‖ = 1) :
    Psi (fun j : Fin c => tc y j.val) = fun k => y ⟨k.val, lt_of_lt_of_le k.isLt hcD⟩ := by
  funext k
  unfold Psi
  have : ∏ l ∈ Finset.range k.val, Real.sqrt (1 - ext0 (fun j : Fin c => tc y j.val) l ^ 2) =
      ∏ l ∈ Finset.range k.val, Real.sqrt (1 - tc y l ^ 2) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    have hl' : l < c := lt_trans (Finset.mem_range.1 hl) k.isLt
    simp [ext0, hl']
  rw [this, Pp_eq y hy, tP y hy]
  simp [co, lt_of_lt_of_le k.isLt hcD]

theorem measurable_projc (D c : ℕ) (hcD : c ≤ D) :
    Measurable (fun y : Sph D => fun k : Fin c => (y : V D) ⟨k.val, lt_of_lt_of_le k.isLt hcD⟩) :=
  measurable_pi_lambda _ fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, lt_of_lt_of_le k.isLt hcD⟩ : Fin D)).continuous.measurable.comp
      measurable_subtype_coe

noncomputable def rho (m c : ℕ) : Measure (Fin c → ℝ) :=
  (Measure.pi (fun j : Fin c => sphMarg (m + 1 - ((Fin.last c).succAbove j : ℕ)))).map Psi

theorem key (m c : ℕ) (hc : c + 1 ≤ m) :
    (unifSphere (m + 1)).map (fun y : Sph (m + 1) =>
      ((fun k : Fin c => (y : V (m + 1)) ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩),
        tc (y : V (m + 1)) c)) = (rho m c).prod (sphMarg (m + 1 - c)) := by
  set μ : Fin (c + 1) → Measure ℝ := fun k => sphMarg (m + 1 - k)
  have hsd := seq_decomp (c + 1) m hc
  set T := fun y : Sph (m + 1) => fun k : Fin (c + 1) => tc (y : V (m + 1)) k
  have hT : Measurable T :=
    measurable_pi_lambda _ fun k => (measurable_tc _ _).comp measurable_subtype_coe
  set g : ℝ × (Fin c → ℝ) → (Fin c → ℝ) × ℝ := fun p => (Psi p.2, p.1)
  have hg : Measurable g := ((measurable_Psi c).comp measurable_snd).prodMk measurable_fst
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (c + 1) => ℝ) (Fin.last c)
  have hcomp : (fun y : Sph (m + 1) =>
      ((fun k : Fin c => (y : V (m + 1)) ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩),
        tc (y : V (m + 1)) c)) = (g ∘ e) ∘ T := by
    funext y
    refine Prod.ext ?_ ?_
    · show _ = Psi (fun j : Fin c => tc (y : V (m + 1)) ((Fin.last c).succAbove j : ℕ))
      simp only [Fin.succAbove_last, Fin.val_castSucc]
      rw [Psi_tc (by omega) _ (by simp)]
    · show _ = tc (y : V (m + 1)) ((Fin.last c : Fin (c + 1)) : ℕ)
      simp
  rw [hcomp, ← Measure.map_map (hg.comp e.measurable) hT, hsd,
    ← Measure.map_map hg e.measurable, (measurePreserving_piFinSuccAbove μ (Fin.last c)).map_eq]
  have : g = Prod.map Psi id ∘ Prod.swap := rfl
  rw [this, ← Measure.map_map ((measurable_Psi c).prodMap measurable_id) measurable_swap,
    Measure.prod_swap, ← Measure.map_prod_map _ _ (measurable_Psi c) measurable_id, Measure.map_id]
  simp [μ, rho]

theorem key_fst (m c : ℕ) (hc : c + 1 ≤ m) :
    (unifSphere (m + 1)).map (fun y : Sph (m + 1) =>
      (fun k : Fin c => (y : V (m + 1)) ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩)) = rho m c := by
  have h := congrArg (Measure.map Prod.fst) (key m c hc)
  have hm : Measurable (fun y : Sph (m + 1) =>
      ((fun k : Fin c => (y : V (m + 1)) ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩),
        tc (y : V (m + 1)) c)) :=
    (measurable_projc (m + 1) c (by omega)).prodMk ((measurable_tc _ _).comp measurable_subtype_coe)
  rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod] at h
  have h1 : sphMarg (m + 1 - c) Set.univ = 1 := by
    haveI := unifSphere_isProb (m + 1 - c) (by omega)
    unfold sphMarg
    rw [Measure.map_apply (measurable_firstCoord _) MeasurableSet.univ]
    simp
  rw [h1, one_smul] at h
  exact h

end RGGThreshold.RBL

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBL

open RGGDetect InnerProductSpace RGGThreshold.RBB

theorem null_span {d n : ℕ} (hn : n < d) (a : Fin n → E d) :
    unifSphere d {y | (y : E d) ∈ Submodule.span ℝ (Set.range a)} = 0 := by
  set W := Submodule.span ℝ (Set.range a)
  have hW : W ≠ ⊤ := by
    intro h
    have h1 : Module.finrank ℝ W ≤ Fintype.card (Fin n) := finrank_range_le_card (R := ℝ) a
    rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  have hS : MeasurableSet {y : Sph d | (y : E d) ∈ W} :=
    W.closed_of_finiteDimensional.measurableSet.preimage measurable_subtype_coe
  unfold unifSphere
  rw [Measure.smul_apply, Measure.toSphere_apply' _ hS]
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' {y : Sph d | (y : E d) ∈ W} : Set (E d)) ⊆
      (W : Set (E d)) := by
    rintro _ ⟨r, _, _, ⟨y, hy, rfl⟩, rfl⟩
    exact W.smul_mem r hy
  have : (volume : Measure (E d)) (Set.Ioo (0 : ℝ) 1 •
      ((↑) '' {y : Sph d | (y : E d) ∈ W} : Set (E d))) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule _ W hW)
  rw [this]; simp

theorem measurableSet_notLI (n d : ℕ) :
    MeasurableSet {x : Config n d | ¬ LinearIndependent ℝ (fun k => (x k : E d))} :=
  (isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun k =>
    continuous_subtype_val.comp (continuous_apply k))).measurableSet.compl

theorem ae_li : ∀ n d : ℕ, n ≤ d → ∀ᵐ x ∂(prior n d), LinearIndependent ℝ (fun k => (x k : E d))
  | 0, d, _ => Filter.Eventually.of_forall fun _ => linearIndependent_empty_type
  | n + 1, d, h => by
    have hP := unifSphere_isProb d (by omega)
    have ih := ae_li n d (by omega)
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sph d) 0
    have hmp : MeasurePreserving e.symm ((unifSphere d).prod (prior n d)) (prior (n + 1) d) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unifSphere d) 0).symm
    have hS := measurableSet_notLI (n + 1) d
    rw [ae_iff]
    rw [← hmp.measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply_symm (hS.preimage e.symm.measurable)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ih] with a ha
    refine measure_mono_null ?_ (null_span (by omega) (fun k => (a k : E d)))
    intro y hy
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hy
    by_contra hy'
    apply hy
    have : (fun k => ((e.symm (y, a)) k : E d)) = Fin.cons (y : E d) (fun k => (a k : E d)) := by
      have h1 : e.symm (y, a) = Fin.insertNth 0 y a := rfl
      rw [h1, Fin.insertNth_zero']
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> simp
    rw [this, linearIndependent_finCons]
    exact ⟨ha, hy'⟩

theorem ae_section {n d : ℕ} (hnd : n + 1 ≤ d) (i : Fin (n + 1)) :
    ∀ᵐ a ∂(prior n d), ∃ y : Sph d,
      LinearIndependent ℝ (fun k => ((Fin.insertNth i y a : Config (n + 1) d) k : E d)) := by
  have hP := unifSphere_isProb d (by omega)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sph d) i
  have hmp : MeasurePreserving e.symm ((unifSphere d).prod (prior n d)) (prior (n + 1) d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unifSphere d) i).symm
  have hS := measurableSet_notLI (n + 1) d
  have h0 := ae_iff.1 (ae_li (n + 1) d hnd)
  rw [← hmp.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hS.preimage e.symm.measurable)] at h0
  have h1 := (lintegral_eq_zero_iff
    (measurable_measure_prodMk_right (hS.preimage e.symm.measurable))).1 h0
  filter_upwards [h1] with a ha
  by_contra hne
  push_neg at hne
  have : (fun y => (y, a)) ⁻¹' (e.symm ⁻¹' {x : Config (n + 1) d |
      ¬ LinearIndependent ℝ (fun k => (x k : E d))}) = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true, Set.mem_setOf_eq]
    exact hne y
  simp only [Pi.zero_apply] at ha
  rw [this, measure_univ] at ha
  exact one_ne_zero ha

theorem claim2 (n d : ℕ) (hnd : n ≤ d) (i : Fin n) :
    (prior n d).map (fun x : Config n d =>
        fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩) =
      (unifSphere d).map (fun y : Sph d =>
        fun k : Fin i.val => (y : E d) ⟨k.val, lt_of_lt_of_le (k.isLt.trans i.isLt) hnd⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hP := unifSphere_isProb d (by omega)
  haveI : IsProbabilityMeasure (prior n d) := by unfold prior; infer_instance
  set G := fun x : Config (n + 1) d =>
    fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩ with hGdef
  have hG : Measurable G := measurable_pi_lambda _ fun k => measurable_gsCoord _ _
  have hproj := measurable_proj (d := d) (m := i.val) (by omega)
  ext B hB
  rw [Measure.map_apply hG hB, Measure.map_apply hproj hB]
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sph d) i
  have hmp : MeasurePreserving e.symm ((unifSphere d).prod (prior n d)) (prior (n + 1) d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unifSphere d) i).symm
  have hGB : MeasurableSet (G ⁻¹' B) := hG hB
  rw [← hmp.measure_preimage hGB.nullMeasurableSet,
    Measure.prod_apply_symm (hGB.preimage e.symm.measurable)]
  have hae : ∀ᵐ a ∂(prior n d), unifSphere d ((fun y => (y, a)) ⁻¹' (e.symm ⁻¹' (G ⁻¹' B))) =
      unifSphere d ((fun y : Sph d => fun k : Fin i.val =>
        (y : E d) ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩) ⁻¹' B) := by
    filter_upwards [ae_section (by omega) i] with a ha
    obtain ⟨y1, hy1⟩ := ha
    let eh : Fin i.val → E d := fun k => gramSchmidtNormed ℝ
      (fun j => ((Fin.insertNth i y1 a : Config (n + 1) d) j : E d)) ⟨k.val, k.isLt.trans i.isLt⟩
    have heh : Orthonormal ℝ eh := (gramSchmidtNormed_orthonormal hy1).comp _
      (fun k1 k2 h => Fin.ext (by simpa using congrArg Fin.val h))
    have hset : (fun y => (y, a)) ⁻¹' (e.symm ⁻¹' (G ⁻¹' B)) =
        {y : Sph d | (fun k => inner ℝ (y : E d) (eh k)) ∈ B} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq]
      have h1 : e.symm (y, a) = Fin.insertNth i y a := rfl
      have : G (e.symm (y, a)) = fun k => inner ℝ (y : E d) (eh k) := by
        rw [h1]
        funext k
        rw [hGdef]
        simp only [gsCoord, Fin.insertNth_apply_same]
        congr 1
        apply gsN_congr
        intro j hj
        have hji : j ≠ i :=
          Fin.ne_of_lt (lt_of_le_of_lt hj (Fin.lt_iff_val_lt_val.2 k.isLt))
        obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hji
        simp only [Fin.insertNth_apply_succAbove]
      rw [this]
    rw [hset, rot_proj (by omega) eh heh B hB]
    rfl
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

end RGGThreshold.RBL

open MeasureTheory

namespace RGGThreshold.RBL

open RGGDetect RGGThreshold.RBB

theorem lemma49 (n d : ℕ) (hnd : n ≤ d) (c i : Fin n) (hci : c < i) :
    ProbabilityTheory.condDistrib
        (fun x : RGGDetect.Config n d => gsCoord x i c / residW c.val (gsCoord x) i)
        (fun x : RGGDetect.Config n d =>
          fun k : Fin c.val => gsCoord x i ⟨k.val, k.isLt.trans c.isLt⟩)
        (RGGDetect.prior n d)
      =ᵐ[(RGGDetect.prior n d).map (fun x : RGGDetect.Config n d =>
          fun k : Fin c.val => gsCoord x i ⟨k.val, k.isLt.trans c.isLt⟩)]
      ProbabilityTheory.Kernel.const _ ((RGGDetect.unifSphere (d - c.val)).map firstCoord) ∧
    (RGGDetect.prior n d).map (fun x : RGGDetect.Config n d =>
        fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩) =
      (RGGDetect.unifSphere d).map (fun y : RGGDetect.Sph d =>
        fun k : Fin i.val => (y : EuclideanSpace ℝ (Fin d))
          ⟨k.val, lt_of_lt_of_le (k.isLt.trans i.isLt) hnd⟩) := by
  have h2 := claim2 n d hnd i
  refine ⟨?_, h2⟩
  have hci' : c.val < i.val := hci
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := i.isLt; omega⟩
  set G := fun x : Config n (m + 1) =>
    fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩ with hGdef
  have hG : Measurable G := measurable_pi_lambda _ fun k => measurable_gsCoord _ _
  let πc : (Fin i.val → ℝ) → (Fin c.val → ℝ) := fun v k => v ⟨k.val, k.isLt.trans hci'⟩
  let h : (Fin i.val → ℝ) → ℝ := fun v => v ⟨c.val, hci'⟩ /
    Real.sqrt (1 - ∑ k : Fin i.val, if k.val < c.val then v k * v k else 0)
  have hπc : Measurable πc := measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hh : Measurable h := by
    refine (measurable_pi_apply _).div (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (Finset.measurable_sum _ fun k _ => ?_)))
    by_cases hk : k.val < c.val
    · simp only [hk, if_true]; exact (measurable_pi_apply k).mul (measurable_pi_apply k)
    · simp only [hk, if_false]; exact measurable_const
  have hY : (fun x : Config n (m + 1) => gsCoord x i c / residW c.val (gsCoord x) i) = h ∘ G := by
    funext x
    let g : ℕ → ℝ := fun l => if hl : l < n then gsCoord x i ⟨l, hl⟩ * gsCoord x i ⟨l, hl⟩ else 0
    have e1 : (∑ k : Fin n, if k.val < c.val then gsCoord x i k * gsCoord x i k else 0) =
        ∑ k : Fin n, if k.val < c.val then g k.val else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [g, k.isLt]
    have e2 : (∑ k : Fin i.val, if k.val < c.val then G x k * G x k else 0) =
        ∑ k : Fin i.val, if k.val < c.val then g k.val else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [g, G, k.isLt.trans i.isLt]
    show gsCoord x i c / Real.sqrt (1 - ∑ k : Fin n,
        if k.val < c.val then gsCoord x i k * gsCoord x i k else 0) =
      G x ⟨c.val, hci'⟩ / Real.sqrt (1 - ∑ k : Fin i.val, if k.val < c.val then G x k * G x k else 0)
    rw [e1, e2, sum_fin_ite n c.val c.isLt.le, sum_fin_ite i.val c.val hci'.le]
  set P := fun y : Sph (m + 1) =>
    fun k : Fin i.val => (y : E (m + 1)) ⟨k.val, lt_of_lt_of_le (k.isLt.trans i.isLt) hnd⟩
  have hP : Measurable P := measurable_proj (by omega)
  have hhP : ∀ y : Sph (m + 1), h (P y) = tc (y : V (m + 1)) c.val := by
    intro y
    let g : ℕ → ℝ := fun l => if hl : l < m + 1 then (y : V (m + 1)) ⟨l, hl⟩ ^ 2 else 0
    have e1 : (∑ k : Fin i.val, if k.val < c.val then P y k * P y k else 0) =
        ∑ k : Fin i.val, if k.val < c.val then g k.val else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.val ≤ m := by have := k.isLt; have := i.isLt; omega
      simp [g, P, hk, sq]
    have e2 : (∑ l : Fin (m + 1), if l.val < c.val then (y : V (m + 1)) l ^ 2 else 0) =
        ∑ l : Fin (m + 1), if l.val < c.val then g l.val else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : l.val ≤ m := Nat.lt_succ_iff.mp l.isLt
      simp [g, hl]
    have hc1 : c.val < m + 1 := by omega
    show P y ⟨c.val, hci'⟩ / Real.sqrt (1 - ∑ k : Fin i.val,
        if k.val < c.val then P y k * P y k else 0) =
      (if h : c.val < m + 1 then (y : V (m + 1)) ⟨c.val, h⟩ else 0) /
        Real.sqrt (1 - ∑ l : Fin (m + 1), if l.val < c.val then (y : V (m + 1)) l ^ 2 else 0)
    rw [e1, e2, sum_fin_ite i.val c.val hci'.le, sum_fin_ite (m + 1) c.val hc1.le, dif_pos hc1]
  have hXY : (prior n (m + 1)).map (fun x => (πc (G x), h (G x))) =
      (rho m c.val).prod (sphMarg (m + 1 - c.val)) := by
    rw [show (fun x => (πc (G x), h (G x))) = (fun v => (πc v, h v)) ∘ G from rfl,
      ← Measure.map_map (hπc.prodMk hh) hG, h2, Measure.map_map (hπc.prodMk hh) hP,
      ← key m c.val (by omega)]
    congr 1
    funext y
    exact Prod.ext rfl (hhP y)
  have hXm : (prior n (m + 1)).map (fun x => πc (G x)) = rho m c.val := by
    rw [show (fun x => πc (G x)) = πc ∘ G from rfl, ← Measure.map_map hπc hG, h2,
      Measure.map_map hπc hP, ← key_fst m c.val (by omega)]
    rfl
  haveI : IsFiniteMeasure (rho m c.val) := by unfold rho; infer_instance
  rw [hY]
  refine ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (hπc.comp hG) (hh.comp hG) ?_
  show (prior n (m + 1)).map (fun x => (πc (G x), h (G x))) =
    ((prior n (m + 1)).map (fun x => πc (G x))).compProd _
  rw [hXY, hXm, Measure.compProd_const]
  rfl

end RGGThreshold.RBL

open RGGThreshold RGGDetect in
theorem solution (n d : ℕ) (hnd : n ≤ d) (c i : Fin n) (hci : c < i) :
    ProbabilityTheory.condDistrib
        (fun x : RGGDetect.Config n d => gsCoord x i c / residW c.val (gsCoord x) i)
        (fun x : RGGDetect.Config n d =>
          fun k : Fin c.val => gsCoord x i ⟨k.val, k.isLt.trans c.isLt⟩)
        (RGGDetect.prior n d)
      =ᵐ[(RGGDetect.prior n d).map (fun x : RGGDetect.Config n d =>
          fun k : Fin c.val => gsCoord x i ⟨k.val, k.isLt.trans c.isLt⟩)]
      ProbabilityTheory.Kernel.const _ ((RGGDetect.unifSphere (d - c.val)).map firstCoord) ∧
    (RGGDetect.prior n d).map (fun x : RGGDetect.Config n d =>
        fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩) =
      (RGGDetect.unifSphere d).map (fun y : RGGDetect.Sph d =>
        fun k : Fin i.val => (y : EuclideanSpace ℝ (Fin d))
          ⟨k.val, lt_of_lt_of_le (k.isLt.trans i.isLt) hnd⟩) :=
  RGGThreshold.RBL.lemma49 n d hnd c i hci
