-- Prove2me | solution 1 for ProbabilityTheory.complexDirichletDensity_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:52:44.701534+00:00
-- url     : https://prove2.me/submissions/72e2a147-0594-40e4-a92a-613090a3c326

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
public import Theorems.hex_d3.hex_83.Thm_DirichletTransform_regDirichletDensity_ofReal_eq
public import Theorems.hex_58.hex_a5.Thm_Complex_sum_re_pos_of_mem_mvBetaConvergent


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (u : ι → ℝ) :
    complexDirichletDensity (fun i ↦ (b i : ℂ)) u = (dirichletPdfReal b u : ℂ) := by
  have hgamma : Gamma (∑ i, (b i : ℂ)) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (sum_re_pos_of_mem_mvBetaConvergent (fun i ↦ hb i))
  rw [complexDirichletDensity, DirichletTransform.regDirichletDensity_ofReal_eq hb]
  field_simp
end ProbabilityTheory
