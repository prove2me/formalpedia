-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonSPartialSum_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:32:16.457484+00:00
-- url     : https://prove2.me/submissions/b0661b36-440d-4a6a-8f45-1e0284933c1a

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
public import Theorems.hex_86.hex_c2.Thm_DirichletTransform_analyticAt_regCarlsonR_comp

section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem analyticOnNhd_regCarlsonSTerm_joint (n : ℕ) :
    AnalyticOnNhd ℂ (fun q : Sum ι ι → ℂ =>
      (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n (fun i => q (.inr i)) (fun i => q (.inl i)))
      Set.univ := by
  intro q _
  exact analyticAt_const.mul (analyticAt_regCarlsonR_comp
    (b := fun q : Sum ι ι → ℂ => fun i => q (.inl i))
    (z := fun q : Sum ι ι → ℂ => fun i => q (.inr i)) (x := q)
    (fun i => (ContinuousLinearMap.proj (R := ℂ) (.inl i)).analyticAt q)
    (fun i => (ContinuousLinearMap.proj (R := ℂ) (.inr i)).analyticAt q) n)
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (N : ℕ) :
    AnalyticOnNhd ℂ (fun q : Sum ι ι → ℂ =>
      regCarlsonSPartialSum N (fun i => q (.inr i)) (fun i => q (.inl i))) Set.univ :=
  Finset.analyticOnNhd_fun_sum _ (fun n _ => analyticOnNhd_regCarlsonSTerm_joint n)
end DirichletTransform
