-- Prove2me | Definitions.hex_dc.hex_bf.Def_DeGiorgi_UnitBallApproximationCore_Rescaling
-- name    : DeGiorgi_UnitBallApproximationCore_Rescaling
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:47:10.413624+00:00
-- url     : https://prove2.me/theorems/dcbfcd57-feae-5939-8376-9fdc4cb7152c
-- title:
--   Rescaling
-- statement:
--   Definitions and structural lemmas for Rescaling, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Rescaling.lean

import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def unitBallDilate (lam : ℝ) (u : E → ℝ) : E → ℝ :=
  fun x => u (lam⁻¹ • x)
omit [NeZero d] in
lemma rescale_memLp_helper {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {f : E → ℝ}
    (hR : 0 < R) (hf : MemLp f p (volume.restrict (Metric.ball x₀ R))) :
    MemLp (fun z => f (x₀ + R • z)) p (volume.restrict (Metric.ball (0 : E) 1)) := by
  set T := fun z : E => x₀ + R • z
  have hT_emb : MeasurableEmbedding T :=
    ((MeasurableEquiv.addLeft x₀).measurableEmbedding).comp
      ((Homeomorph.smul (isUnit_iff_ne_zero.2 hR.ne').unit).toMeasurableEquiv.measurableEmbedding)
  have hpre : T ⁻¹' (Metric.ball x₀ R) = Metric.ball (0 : E) 1 := by
    ext z
    simp only [T, mem_preimage, Metric.mem_ball, dist_comm, dist_eq_norm]
    constructor
    · intro h
      have : x₀ - (x₀ + R • z) = -(R • z) := by abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hR.le] at h
      simp only [sub_zero]
      rwa [show R * ‖z‖ < R ↔ ‖z‖ < 1 from by constructor <;> intro hh <;> nlinarith] at h
    · intro h
      simp only [sub_zero] at h
      have : x₀ - (x₀ + R • z) = -(R • z) := by abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
  rw [show (fun z => f (x₀ + R • z)) = f ∘ T from rfl, ← hpre,
    ← hT_emb.memLp_map_measure_iff, ← hT_emb.restrict_map,
    show Measure.map T volume =
        ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E) from by
          rw [show T = (fun z => x₀ + z) ∘ (fun z => R • z) from rfl,
            ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul R),
            Measure.map_addHaar_smul volume hR.ne', Measure.map_smul,
            (measurePreserving_add_left volume x₀).map_eq, abs_inv],
    Measure.restrict_smul]
  exact hf.smul_measure ENNReal.ofReal_ne_top
omit [NeZero d] in
lemma rescale_cov_helper {x₀ : E} {R : ℝ} (hR : 0 < R) (f : E → ℝ) :
    ∫ z in Metric.ball (0 : E) 1, f (x₀ + R • z) =
      (R ^ Module.finrank ℝ E)⁻¹ * ∫ x in Metric.ball x₀ R, f x := by
  open scoped Pointwise in
  have hscale := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (x₀ + x))
    (Metric.ball (0 : E) 1) hR
  open scoped Pointwise in
  rw [show R • Metric.ball (0 : E) 1 = Metric.ball (0 : E) R from by
    rw [smul_unitBall hR.ne']
    simp [Real.norm_of_nonneg hR.le]] at hscale
  rw [hscale]
  congr 1
  rw [show Metric.ball x₀ R = (x₀ + ·) '' Metric.ball (0 : E) R from by simp]
  exact ((measurePreserving_add_left volume x₀).setIntegral_image_emb
    (MeasurableEquiv.addLeft x₀).measurableEmbedding f (Metric.ball (0 : E) R)).symm
omit [NeZero d] in
lemma weakPartialDeriv_rescale_to_unitBall
    {i : Fin d} {x₀ : E} {R : ℝ} {u g : E → ℝ}
    (hR : 0 < R)
    (hg_weak : HasWeakPartialDeriv i g u (Metric.ball x₀ R)) :
    HasWeakPartialDeriv i (fun z => R * g (x₀ + R • z)) (fun z => u (x₀ + R • z))
      (Metric.ball (0 : E) 1) := by
  intro φ hφ_smooth hφ_supp hφ_sub
  set ψ : E → ℝ := fun x => φ (R⁻¹ • (x - x₀))
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hφ_smooth.comp ((contDiff_const_smul R⁻¹).comp (contDiff_id.sub contDiff_const))
  have hψ_supp : HasCompactSupport ψ := by
    set h : E ≃ₜ E := (Homeomorph.addRight (-x₀)).trans
      (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
    exact (show ψ = φ ∘ h from by
      ext x
      simp [ψ, h, Homeomorph.addRight, Homeomorph.smulOfNeZero, sub_eq_add_neg]) ▸
      hφ_supp.comp_homeomorph h
  have hψ_tsub : tsupport ψ ⊆ Metric.ball x₀ R := by
    intro x hx
    have hcont : Continuous (fun x : E => R⁻¹ • (x - x₀)) :=
      (continuous_const_smul R⁻¹).comp (continuous_id.sub continuous_const)
    have h2 := hφ_sub ((tsupport_comp_subset_preimage _ hcont) hx)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at h2
    rw [Metric.mem_ball, dist_eq_norm]
    rwa [inv_mul_lt_iff₀ hR, mul_one] at h2
  have key := hg_weak ψ hψ_smooth hψ_supp hψ_tsub
  have hψ_at_T : ∀ z : E, ψ (x₀ + R • z) = φ z := fun z => by
    show φ (R⁻¹ • ((x₀ + R • z) - x₀)) = φ z
    simp [smul_smul, inv_mul_cancel₀ hR.ne']
  have hfderiv_rel : ∀ z : E, (fderiv ℝ φ z) (EuclideanSpace.single i 1) =
      R * (fderiv ℝ ψ (x₀ + R • z)) (EuclideanSpace.single i 1) := by
    intro z
    set S := fun x : E => R⁻¹ • (x - x₀)
    have harg : S (x₀ + R • z) = z := by
      simp [S, smul_smul, inv_mul_cancel₀ hR.ne']
    have hS_fd : HasFDerivAt S (R⁻¹ • ContinuousLinearMap.id ℝ E) (x₀ + R • z) := by
      have h3 := (hasFDerivAt_id (𝕜 := ℝ) (x₀ + R • z)).sub
        (hasFDerivAt_const (𝕜 := ℝ) x₀ (x₀ + R • z))
      simp only [sub_zero] at h3
      exact h3.const_smul R⁻¹
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ z) z :=
      ((hφ_smooth.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt
    rw [← harg] at hφ_at
    have h_comp := hφ_at.comp (x₀ + R • z) hS_fd
    rw [harg] at h_comp
    rw [show ψ = φ ∘ S from rfl, h_comp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  set c := (R ^ Module.finrank ℝ E)⁻¹
  have lhs_eq :
      ∫ z in Metric.ball (0 : E) 1, u (x₀ + R • z) * (fderiv ℝ φ z) (EuclideanSpace.single i 1) =
        R * (c * ∫ x in Metric.ball x₀ R, u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) := by
    simp_rw [hfderiv_rel, show ∀ z : E,
      u (x₀ + R • z) * (R * (fderiv ℝ ψ (x₀ + R • z)) (EuclideanSpace.single i 1)) =
        R * (u (x₀ + R • z) * (fderiv ℝ ψ (x₀ + R • z)) (EuclideanSpace.single i 1))
      from fun z => by ring]
    rw [integral_const_mul]
    congr 1
    exact rescale_cov_helper hR
      (fun x => u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
  have rhs_eq :
      -∫ z in Metric.ball (0 : E) 1, R * g (x₀ + R • z) * φ z =
        -(R * (c * ∫ x in Metric.ball x₀ R, g x * ψ x)) := by
    simp_rw [show ∀ z, R * g (x₀ + R • z) * φ z =
      R * (g (x₀ + R • z) * ψ (x₀ + R • z)) from
      fun z => by rw [hψ_at_T]; ring]
    rw [integral_const_mul]
    congr 1
    congr 1
    exact rescale_cov_helper hR (fun x => g x * ψ x)
  rw [lhs_eq, rhs_eq, key]
  ring
noncomputable def MemW1pWitness.rescale_to_unitBall
    {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {u : E → ℝ}
    (hR : 0 < R)
    (hw : MemW1pWitness p u (Metric.ball x₀ R)) :
    MemW1pWitness p (fun z => u (x₀ + R • z)) (Metric.ball (0 : E) 1) where
  memLp := by
    exact rescale_memLp_helper hR hw.memLp
  weakGrad := fun z => R • hw.weakGrad (x₀ + R • z)
  weakGrad_component_memLp := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using
      (rescale_memLp_helper (x₀ := x₀) (R := R) hR (hw.weakGrad_component_memLp i)).const_mul R
  isWeakGrad := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using
      weakPartialDeriv_rescale_to_unitBall (x₀ := x₀) (R := R) (u := u)
        (g := fun x => hw.weakGrad x i) hR (hw.isWeakGrad i)
end DeGiorgi


