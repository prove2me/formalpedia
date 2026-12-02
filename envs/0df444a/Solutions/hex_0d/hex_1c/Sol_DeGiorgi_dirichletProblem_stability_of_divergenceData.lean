-- Prove2me | solution 1 for DeGiorgi.dirichletProblem_stability_of_divergenceData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:55.181539+00:00
-- url     : https://prove2.me/submissions/ca9c136d-0346-4808-aef8-853563d70997

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Theorems.hex_26.hex_f1.Thm_DeGiorgi_weakSolution_stability
import Theorems.hex_59.hex_31.Thm_DeGiorgi_isWeakSolution_subDatum_of_dirichletProblem
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_10.Thm_DeGiorgi_weakProblemRHSOfFieldAndDatum_bound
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
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω)
    {u₀ : E → ℝ} (hu₀ : MemW1p 2 u₀ Ω)
    {F : E → E} (hF : MemLp F 2 (volume.restrict Ω))
    {u : E → ℝ}
    (hu : IsDirichletWeakSolutionOfDivergenceData A u₀ F u)
    (hw : MemW1pWitness 2 (fun x => u x - u₀ x) Ω) :
    (∫ x, ‖hw.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) ≤
      A.lam⁻¹ *
        ((∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) +
          A.Λ * (∫ x, ‖(DeGiorgi.MemW1p.someWitness hu₀).weakGrad x‖ ^ (2 : ℝ)
            ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ))) := by
  let hu₀w : MemW1pWitness 2 u₀ Ω := DeGiorgi.MemW1p.someWitness hu₀
  have hwsol :
      IsWeakSolution (d := d)
        ⟨Ω, hΩ, hΩ_bdd, A, weakProblemRHSOfFieldAndDatum (A := A) (Ω := Ω) F hu₀w⟩
        (fun x => u x - u₀ x) := by
    exact isWeakSolution_subDatum_of_dirichletProblem (Ω := Ω) hΩ hΩ_bdd A hu₀ hu
  have hbound :
      ∀ v : E → ℝ, MemH01 v Ω →
        ∀ hv : MemW1pWitness 2 v Ω,
          |weakProblemRHSOfFieldAndDatum (A := A) (Ω := Ω) F hu₀w v| ≤
            ((∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) +
              A.Λ * (∫ x, ‖hu₀w.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^
                (1 / (2 : ℝ))) *
            (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
    intro v hv0 hv
    simpa [hu₀w] using weakProblemRHSOfFieldAndDatum_bound hΩ A hF hu₀w v hv0 hv
  exact weakSolution_stability A hu.2.1 hw (C_F :=
    (∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) +
      A.Λ * (∫ x, ‖hu₀w.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)))
    (by
      have hCF_nonneg :
          0 ≤ (∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
        positivity
      have hCU_nonneg :
          0 ≤ A.Λ * (∫ x, ‖hu₀w.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
        exact mul_nonneg A.Λ_nonneg (by positivity)
      exact add_nonneg hCF_nonneg hCU_nonneg)
    hbound
    (hwsol.right hw (fun x => u x - u₀ x) hu.2.1 hw)
end DeGiorgi
