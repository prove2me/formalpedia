-- Prove2me | Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
-- name    : Dirichlet_Transform_Parametric
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:47:09.547699+00:00
-- url     : https://prove2.me/theorems/61b8d222-ebbd-5e1e-8886-3d7f09a3335b
-- title:
--   Parametric
-- statement:
--   Definitions and structural lemmas for Parametric, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
def complexSimplexTangentDeriv (j i : ι)
    (H : ((κ → ℂ) × (ι → ℂ)) → ℂ) (p : (κ → ℂ) × (ι → ℂ)) : ℂ :=
  fderiv ℂ H p (0, Pi.single j 1 - Pi.single i 1)
def shiftedComplexKernelIntegral (i : ι) : List {j : ι // j ≠ i} →
    (((κ → ℂ) × (ι → ℂ)) → ℂ) → ((ι → ℂ) × (κ → ℂ)) → ℂ
  | [], H, p => regDirichletIntegral p.1 (fun u => H (p.2, fun k => (u k : ℂ)))
  | j :: l, H, p =>
      shiftedComplexKernelIntegral i l H (p.1 + Pi.single (j : ι) 1 - Pi.single i 1, p.2) -
        shiftedComplexKernelIntegral i l (complexSimplexTangentDeriv j i H)
          (p.1 + Pi.single (j : ι) 1, p.2)
end DirichletTransform
end


