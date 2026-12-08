-- Prove2me | solution 3 for DirichletTransform.carlsonSIntegral_eq_Gamma_mul_reg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:33:55.885545+00:00
-- url     : https://prove2.me/submissions/2e81de34-1db5-4af6-b28a-25cde543071a

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
theorem solution (b z : ι → ℂ) :
    carlsonSIntegral b z = Gamma (∑ i, b i) * regCarlsonSIntegral b z := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold carlsonSIntegral; try unfold Gamma; try unfold regCarlsonSIntegral; first | rfl | ring | abel | norm_num | simp_all | grind)
