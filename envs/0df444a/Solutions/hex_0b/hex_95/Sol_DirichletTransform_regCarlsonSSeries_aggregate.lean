-- Prove2me | solution 1 for DirichletTransform.regCarlsonSSeries_aggregate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:50:16.596897+00:00
-- url     : https://prove2.me/submissions/c59e59bd-af78-4792-a8d8-e485068d524d

module
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_9b.hex_b2.Thm_DirichletTransform_IsRegCarlsonContinuation_aggregate
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_2d.hex_6c.Thm_DirichletTransform_isRegCarlsonSContinuation_series


set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution {q : ι → κ} (hq : Function.Surjective q)
    (z : κ → ℂ) (b : ι → ℂ) :
    regCarlsonSSeries (z ∘ q) b = regCarlsonSSeries z (stdSimplexAggregate q b) := by
  exact IsRegCarlsonContinuation.aggregate hq
    (isRegCarlsonSContinuation_series (z ∘ q)) (isRegCarlsonSContinuation_series z)
    (Complex.continuous_exp.comp (continuous_carlsonAffineForm z)).continuousOn b
end DirichletTransform
