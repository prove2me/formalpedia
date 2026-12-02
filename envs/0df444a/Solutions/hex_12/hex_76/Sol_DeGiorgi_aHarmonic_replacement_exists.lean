-- Prove2me | solution 1 for DeGiorgi.aHarmonic_replacement_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:59.341396+00:00
-- url     : https://prove2.me/submissions/ea018e95-685c-45fc-81b6-adf06c212456

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Theorems.hex_ff.hex_8f.Thm_DeGiorgi_dirichletProblem_exists_of_divergenceData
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
    {Ω : Set E} (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1p 2 u Ω) :
    ∃ h : E → ℝ,
      IsHomogeneousWeakSolution A h ∧
      MemW01p 2 (fun x => h x - u x) Ω := by
  have hF0 : MemLp (fun _ : E => (0 : E)) 2 (volume.restrict Ω) := by
    exact MeasureTheory.MemLp.zero' (p := (2 : ENNReal)) (μ := volume.restrict Ω)
  obtain ⟨h, hh_mem, hdiff, hweak⟩ :=
    dirichletProblem_exists_of_divergenceData hd hΩ hΩ_bdd A hu hF0
  refine ⟨h, ?_, hdiff⟩
  refine ⟨hh_mem, ?_⟩
  intro hh φ hφ hφw
  have hEq := hweak hh φ hφ hφw
  simpa [divergenceRHSOfField, divergenceRHSIntegrandOfField] using hEq
end DeGiorgi
