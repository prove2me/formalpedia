-- Prove2me | solution 1 for DirichletTransform.differentiable_regCarlsonTaylorTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:57:08.140291+00:00
-- url     : https://prove2.me/submissions/84a2bf3d-c965-4a2c-8062-93ee91ca0172

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_e3.hex_1f.Def_Dirichlet_Average_PowerSeries
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Theorems.hex_16.hex_5f.Thm_DirichletTransform_differentiable_regCarlsonR


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (A : ℂ) (a : ℕ → ℂ) (z : ι → ℂ) (n : ℕ) :
    Differentiable ℂ
      (fun b ↦ a n * regCarlsonR n (fun i ↦ z i - A) b) := by
  exact (differentiable_const (c := a n)).mul
    (differentiable_regCarlsonR n fun i ↦ z i - A)
end DirichletTransform
