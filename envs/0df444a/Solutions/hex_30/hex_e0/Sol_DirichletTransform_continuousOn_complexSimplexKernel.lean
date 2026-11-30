-- Prove2me | solution 1 for DirichletTransform.continuousOn_complexSimplexKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:03:15.880907+00:00
-- url     : https://prove2.me/submissions/e78a42af-a8c9-49a3-a4c2-992493f65806

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
attribute [local fun_prop] Convexity.StdSimplex.continuous_map



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
omit [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {U : Set (κ → ℂ)} {W : Set ((κ → ℂ) × (ι → ℂ))}
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : ContinuousOn H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) :
    ContinuousOn (fun p : (κ → ℂ) × (ι → ℝ) => H (p.1, fun i => (p.2 i : ℂ)))
      (U ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι) :=
  hH.comp (by fun_prop) (fun p hp => hW p.1 hp.1 p.2 hp.2)
end DirichletTransform
