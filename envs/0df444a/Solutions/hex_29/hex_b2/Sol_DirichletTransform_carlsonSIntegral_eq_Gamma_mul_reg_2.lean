-- Prove2me | solution 2 for DirichletTransform.carlsonSIntegral_eq_Gamma_mul_reg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:43:33.909655+00:00
-- url     : https://prove2.me/submissions/eab506c5-515c-4d64-bc58-8bff5715ea16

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
