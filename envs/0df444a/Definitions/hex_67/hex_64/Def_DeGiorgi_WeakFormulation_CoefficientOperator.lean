-- Prove2me | Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
-- name    : DeGiorgi_WeakFormulation_CoefficientOperator
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:59:58.906531+00:00
-- url     : https://prove2.me/theorems/67643bc5-ad5b-5caa-b9b8-b82f560e4831
-- title:
--   Coefficient Operator
-- statement:
--   Definitions and structural lemmas for Coefficient Operator, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/CoefficientOperator.lean

import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_c2.hex_a4.Thm_DeGiorgi_EllipticCoeff_measurable_apply
import Theorems.hex_25.hex_8b.Thm_DeGiorgi_EllipticCoeff_mixed_bound
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_4a.hex_fa.Thm_DeGiorgi_smoothGradToLp_add
import Theorems.hex_bb.hex_14.Thm_DeGiorgi_smoothGradToLp_smul
import Theorems.hex_b3.hex_ef.Thm_DeGiorgi_smoothGradToLp_zero
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def smoothGradSubmodule
    {Ω : Set E} (hΩ : IsOpen Ω) :
    Submodule ℝ (MeasureTheory.Lp E 2 (volume.restrict Ω)) where
  carrier := {G | ∃ u : E → ℝ, ∃ hu : IsSmoothTestOn Ω u, smoothGradToLp hΩ hu = G}
  zero_mem' := by
    exact ⟨fun _ : E => (0 : ℝ), IsSmoothTestOn.zero, smoothGradToLp_zero hΩ⟩
  add_mem' := by
    rintro G H ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨fun x => u x + v x, hu.add hv, smoothGradToLp_add hΩ hu hv⟩
  smul_mem' := by
    intro c G hG
    rcases hG with ⟨u, hu, rfl⟩
    exact ⟨fun x => c * u x, hu.smul c, smoothGradToLp_smul hΩ c hu⟩
theorem matMulE_norm_le_of_mixed_bound
    {Ω : Set E} (A : EllipticCoeff d Ω) {x : E}
    (hx : ∀ ξ ζ : E, |⟪ζ, matMulE (A.a x) ξ⟫_ℝ| ≤ A.Λ * ‖ζ‖ * ‖ξ‖)
    (ξ : E) :
    ‖matMulE (A.a x) ξ‖ ≤ A.Λ * ‖ξ‖ := by
  let η : E := matMulE (A.a x) ξ
  by_cases hη : η = 0
  · simpa [η, hη] using mul_nonneg A.Λ_nonneg (norm_nonneg ξ)
  · have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have hsq :
        ‖η‖ ^ (2 : ℕ) ≤ A.Λ * ‖η‖ * ‖ξ‖ := by
      simpa [η, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖η‖),
        pow_two, mul_assoc, mul_left_comm, mul_comm] using hx ξ η
    nlinarith [hsq, hη_pos, A.Λ_nonneg, norm_nonneg ξ]
theorem ae_matMulE_norm_le
    {Ω : Set E} (A : EllipticCoeff d Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), ∀ ξ : E,
      ‖matMulE (A.a x) ξ‖ ≤ A.Λ * ‖ξ‖ := by
  filter_upwards [A.mixed_bound] with x hx
  exact matMulE_norm_le_of_mixed_bound A hx
theorem coeffAction_component_memLp
    {Ω : Set E} (A : EllipticCoeff d Ω)
    {g : E → E} (hg : MemLp g 2 (volume.restrict Ω)) (i : Fin d) :
    MemLp (fun x => matMulE (A.a x) (g x) i) 2 (volume.restrict Ω) := by
  refine MemLp.of_le_mul (g := fun x => ‖g x‖) (c := A.Λ) hg.norm ?_ ?_
  · have hmeas :
        AEMeasurable
          (fun x => ∑ j : Fin d, A.a x i j * (g x).ofLp j)
          (volume.restrict Ω) := by
      have hg_ofLp_cont : Continuous (fun y : E => (WithLp.ofLp y : Fin d → ℝ)) := by
        simpa using (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
      have hg_ofLp :
          AEStronglyMeasurable (fun x => (WithLp.ofLp (g x) : Fin d → ℝ)) (volume.restrict Ω) :=
        hg_ofLp_cont.comp_aestronglyMeasurable hg.aestronglyMeasurable
      have hmeas_sum :
          AEMeasurable
            (∑ j : Fin d, fun x => A.a x i j * (g x).ofLp j)
            (volume.restrict Ω) := by
        refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d)))
          (f := fun j x => A.a x i j * (g x).ofLp j) ?_
        intro j _
        have hgj : AEMeasurable (fun x => (g x).ofLp j) (volume.restrict Ω) := by
          simpa using
            (Continuous.comp_aestronglyMeasurable (continuous_apply j)
              hg_ofLp).aemeasurable
        exact (A.measurable_apply i j).aemeasurable.mul hgj
      convert hmeas_sum using 1
      ext x
      simp
    simpa [matMulE_apply, Matrix.mulVec, dotProduct] using hmeas.aestronglyMeasurable
  · filter_upwards [ae_matMulE_norm_le A] with x hx
    calc
      ‖matMulE (A.a x) (g x) i‖ ≤ ‖matMulE (A.a x) (g x)‖ := by
        simpa using (PiLp.norm_apply_le (matMulE (A.a x) (g x)) i)
      _ ≤ A.Λ * ‖‖g x‖‖ := by
            simpa using hx (g x)
theorem coeffAction_memLp
    {Ω : Set E} (A : EllipticCoeff d Ω)
    {g : E → E} (hg : MemLp g 2 (volume.restrict Ω)) :
    MemLp (fun x => matMulE (A.a x) (g x)) 2 (volume.restrict Ω) := by
  refine MemLp.of_eval_piLp ?_
  intro i
  exact coeffAction_component_memLp A hg i
noncomputable def coeffApplyLp
    {Ω : Set E} (A : EllipticCoeff d Ω)
    (g : MeasureTheory.Lp E 2 (volume.restrict Ω)) :
    MeasureTheory.Lp E 2 (volume.restrict Ω) := by
  let hg : MemLp (fun x => g x) 2 (volume.restrict Ω) := Lp.memLp g
  let hAg : MemLp (fun x => matMulE (A.a x) (g x)) 2 (volume.restrict Ω) :=
    coeffAction_memLp A hg
  exact hAg.toLp (fun x => matMulE (A.a x) (g x))
theorem coeffApplyLp_ae_eq
    {Ω : Set E} (A : EllipticCoeff d Ω)
    (g : MeasureTheory.Lp E 2 (volume.restrict Ω)) :
    coeffApplyLp A g =ᵐ[volume.restrict Ω] fun x => matMulE (A.a x) (g x) := by
  simpa [coeffApplyLp] using
    (MemLp.coeFn_toLp (coeffAction_memLp A (Lp.memLp g)))
noncomputable def coeffMulLpL
    {Ω : Set E} (A : EllipticCoeff d Ω) :
    MeasureTheory.Lp E 2 (volume.restrict Ω) →L[ℝ]
      MeasureTheory.Lp E 2 (volume.restrict Ω) := by
  let f : MeasureTheory.Lp E 2 (volume.restrict Ω) →ₗ[ℝ]
      MeasureTheory.Lp E 2 (volume.restrict Ω) := {
    toFun := coeffApplyLp A
    map_add' := by
      intro g h
      apply Lp.ext
      let hAgh : MemLp (fun x => matMulE (A.a x) ((g + h) x)) 2 (volume.restrict Ω) :=
        coeffAction_memLp A (Lp.memLp (g + h))
      filter_upwards
        [MemLp.coeFn_toLp hAgh, coeffApplyLp_ae_eq A g, coeffApplyLp_ae_eq A h, Lp.coeFn_add g h,
          Lp.coeFn_add (coeffApplyLp A g) (coeffApplyLp A h)] with x hx_gh hx_g hx_h hx_add hx_sum
      have hpoint : matMulE (A.a x) ((g + h) x) = coeffApplyLp A g x + coeffApplyLp A h x := by
        rw [hx_add, hx_g, hx_h]
        ext i
        simp [matMulE_apply, Matrix.mulVec_add]
      exact hx_gh.trans (hpoint.trans hx_sum.symm)
    map_smul' := by
      intro c g
      apply Lp.ext
      filter_upwards
        [coeffApplyLp_ae_eq A (c • g), coeffApplyLp_ae_eq A g, Lp.coeFn_smul c g,
          Lp.coeFn_smul c (coeffApplyLp A g)] with x hx_cg hx_g hx_smul hx_out
      have hpoint : matMulE (A.a x) ((c • g) x) = c • coeffApplyLp A g x := by
        rw [hx_smul, hx_g]
        ext i
        simp [Pi.smul_apply, matMulE_apply, Matrix.mulVec_smul]
      exact hx_cg.trans (hpoint.trans hx_out.symm) }
  refine f.mkContinuous A.Λ ?_
  intro g
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeffApplyLp_ae_eq A g, ae_matMulE_norm_le A] with x hx_toLp hx_bound
  calc
    ‖coeffApplyLp A g x‖ = ‖matMulE (A.a x) (g x)‖ := by
      rw [hx_toLp]
    _ ≤ A.Λ * ‖g x‖ := hx_bound (g x)
theorem norm_coeffMulLpL_le
    {Ω : Set E} (A : EllipticCoeff d Ω)
    (g : MeasureTheory.Lp E 2 (volume.restrict Ω)) :
    ‖coeffMulLpL A g‖ ≤ A.Λ * ‖g‖ := by
  let hg : MemLp (fun x => g x) 2 (volume.restrict Ω) := Lp.memLp g
  let hAg : MemLp (fun x => matMulE (A.a x) (g x)) 2 (volume.restrict Ω) :=
    coeffAction_memLp A hg
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [MemLp.coeFn_toLp hAg, ae_matMulE_norm_le A] with x hx_toLp hx_bound
  calc
    ‖hAg.toLp (fun x => matMulE (A.a x) (g x)) x‖ = ‖matMulE (A.a x) (g x)‖ := by
      rw [hx_toLp]
    _ ≤ A.Λ * ‖g x‖ := hx_bound (g x)
noncomputable def coeffBilinSubmodule
    {Ω : Set E} (A : EllipticCoeff d Ω)
    (H : Submodule ℝ (MeasureTheory.Lp E 2 (volume.restrict Ω))) :
    H →L[ℝ] H →L[ℝ] ℝ := by
  refine LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun g h => ⟪coeffMulLpL A (H.subtypeL g), H.subtypeL h⟫_ℝ)
      (by intro g₁ g₂ h; simp [inner_add_left])
      (by intro c g h; simp [inner_smul_left])
      (by intro g h₁ h₂; simp [inner_add_right])
      (by intro c g h; simp [inner_smul_right]))
    A.Λ ?_
  intro g h
  calc
    ‖⟪coeffMulLpL A (H.subtypeL g), H.subtypeL h⟫_ℝ‖
        ≤ ‖coeffMulLpL A (H.subtypeL g)‖ * ‖H.subtypeL h‖ := by
            simpa using
              (norm_inner_le_norm (𝕜 := ℝ) (coeffMulLpL A (H.subtypeL g)) (H.subtypeL h))
    _ ≤ (A.Λ * ‖H.subtypeL g‖) * ‖H.subtypeL h‖ := by
          gcongr
          exact norm_coeffMulLpL_le A (H.subtypeL g)
    _ = A.Λ * ‖g‖ * ‖h‖ := by
          simp [mul_assoc]
end DeGiorgi


