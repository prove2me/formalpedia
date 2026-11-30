-- Prove2me | Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
-- name    : Dirichlet_Average_CauchyContinuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:40:22.547665+00:00
-- url     : https://prove2.me/theorems/c13a58ff-07df-5e9c-b208-0fd661a95fa8
-- title:
--   Cauchy Continuation
-- statement:
--   Definitions and structural lemmas for Cauchy Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean

module
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Metric
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def continuedRegCarlsonCauchyRepresentation
    (n : ℕ) (b z : ι → ℂ) (c : ℂ) (R : ℝ) (f : ℂ → ℂ) : ℂ :=
  (n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹ *
    ∮ s in C(c, R), continuedRegCarlsonResolvent n b z s * f s
end DirichletTransform
end


