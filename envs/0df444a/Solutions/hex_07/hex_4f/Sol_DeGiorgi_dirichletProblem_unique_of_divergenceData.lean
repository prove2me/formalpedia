-- Prove2me | solution 1 for DeGiorgi.dirichletProblem_unique_of_divergenceData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:09:53.820901+00:00
-- url     : https://prove2.me/submissions/3a01c675-02fa-46e3-81ef-adef5e320730

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Theorems.hex_46.hex_5c.Thm_DeGiorgi_weakProblem_unique
import Theorems.hex_59.hex_31.Thm_DeGiorgi_isWeakSolution_subDatum_of_dirichletProblem
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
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
    (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω)
    {u₀ : E → ℝ} (hu₀ : MemW1p 2 u₀ Ω)
    {F : E → E} (_hF : MemLp F 2 (volume.restrict Ω))
    {u v : E → ℝ}
    (hu : IsDirichletWeakSolutionOfDivergenceData A u₀ F u)
    (hv : IsDirichletWeakSolutionOfDivergenceData A u₀ F v) :
    u =ᵐ[volume.restrict Ω] v := by
  let P : WeakProblem (d := d) :=
    ⟨Ω, hΩ, hΩ_bdd, A,
      weakProblemRHSOfFieldAndDatum (A := A) (Ω := Ω) F
        (DeGiorgi.MemW1p.someWitness hu₀)⟩
  have hu_shift :
      IsWeakSolution P (fun x => u x - u₀ x) := by
    exact isWeakSolution_subDatum_of_dirichletProblem (Ω := Ω) hΩ hΩ_bdd A hu₀ hu
  have hv_shift :
      IsWeakSolution P (fun x => v x - u₀ x) := by
    exact isWeakSolution_subDatum_of_dirichletProblem (Ω := Ω) hΩ hΩ_bdd A hu₀ hv
  have hshift_eq :
      (fun x => u x - u₀ x) =ᵐ[volume.restrict Ω] (fun x => v x - u₀ x) := by
    simpa [P] using weakProblem_unique hd hu_shift hv_shift
  filter_upwards [hshift_eq] with x hx
  linarith
end DeGiorgi
