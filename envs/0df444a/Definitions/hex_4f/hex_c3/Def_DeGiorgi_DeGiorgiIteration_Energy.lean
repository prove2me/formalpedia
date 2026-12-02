-- Prove2me | Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
-- name    : DeGiorgi_DeGiorgiIteration_Energy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:13:51.107999+00:00
-- url     : https://prove2.me/theorems/4fc3babb-de3f-5746-ae6f-61f93dbb177c
-- title:
--   Energy
-- statement:
--   Definitions and structural lemmas for Energy, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
section WeightedPDE
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def deGiorgiFderivVec
    (η : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ η x)
noncomputable def MemW1pWitness.sub
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    MemW1pWitness 2 (fun x => u x - v x) Ω where
  memLp := hu.memLp.sub hv.memLp
  weakGrad := fun x => hu.weakGrad x - hv.weakGrad x
  weakGrad_component_memLp := by
    intro i
    exact (hu.weakGrad_component_memLp i).sub (hv.weakGrad_component_memLp i)
  isWeakGrad := by
    intro i φ hφ hφ_supp hφ_sub
    let ei : E := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hv_eq := hv.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hv_int : Integrable (fun x => v x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hv_loc : LocallyIntegrable v (volume.restrict Ω) :=
        hv.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hv_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hgu_int : Integrable (fun x => (hu.weakGrad x).ofLp i * φ x) (volume.restrict Ω) := by
      have hgu_loc : LocallyIntegrable (fun x => (hu.weakGrad x).ofLp i) (volume.restrict Ω) :=
        (hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hgv_int : Integrable (fun x => (hv.weakGrad x).ofLp i * φ x) (volume.restrict Ω) := by
      have hgv_loc : LocallyIntegrable (fun x => (hv.weakGrad x).ofLp i) (volume.restrict Ω) :=
        (hv.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgv_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hfun :
        (fun x => (u x - v x) * (fderiv ℝ φ x) ei) =
          (fun x => u x * (fderiv ℝ φ x) ei - v x * (fderiv ℝ φ x) ei) := by
      ext x
      ring
    have hgrad :
        (fun x => (((hu.weakGrad x - hv.weakGrad x)).ofLp i) * φ x) =
          (fun x => (hu.weakGrad x).ofLp i * φ x - (hv.weakGrad x).ofLp i * φ x) := by
      ext x
      simp [PiLp.sub_apply]
      ring
    rw [hfun, integral_sub hu_int hv_int, hu_eq, hv_eq, hgrad, integral_sub hgu_int hgv_int]
    ring
noncomputable def deGiorgiCutoffTestWitnessWeighted
    {Ω : Set E}
    (hΩ : IsOpen Ω)
    {u η : E → ℝ} {k C₀ C₁ : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  let hwη :=
    hw_trunc.mul_smooth_bounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound
  exact
    hwη.mul_smooth_bounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound
end WeightedPDE
end DeGiorgi


