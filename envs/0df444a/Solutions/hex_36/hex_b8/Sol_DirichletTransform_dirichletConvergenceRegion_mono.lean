-- Prove2me | solution 1 for DirichletTransform.dirichletConvergenceRegion_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:57:20.364385+00:00
-- url     : https://prove2.me/submissions/294f8018-dc07-4d0b-952d-7c9eae97532a

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {N M : ℕ} (hNM : N ≤ M) :
    dirichletConvergenceRegion (ι := ι) N ⊆ dirichletConvergenceRegion M := by
  intro b hb i
  exact (neg_le_neg (Nat.cast_le.mpr hNM)).trans_lt (hb i)
end DirichletTransform
