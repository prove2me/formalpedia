-- Prove2me | solution 1 for DirichletTransform.carlsonAffineForm_mem_rightHalfPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:58:39.991951+00:00
-- url     : https://prove2.me/submissions/660f81de-0af9-463d-8586-41a392fe0474

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    carlsonAffineForm z u ∈ carlsonRightHalfPlane := by
  have hsubset : Set.range z ⊆ carlsonRightHalfPlane := by
    intro w hw
    rcases hw with ⟨i, rfl⟩
    exact hz i
  exact convexHull_min hsubset convex_carlsonRightHalfPlane
    (carlsonAffineForm_mem_convexHull z hu)
end DirichletTransform
