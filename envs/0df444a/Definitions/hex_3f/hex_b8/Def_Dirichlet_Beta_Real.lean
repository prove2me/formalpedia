-- Prove2me | Definitions.hex_3f.hex_b8.Def_Dirichlet_Beta_Real
-- name    : Dirichlet_Beta_Real
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:38:53.905433+00:00
-- url     : https://prove2.me/theorems/3fb85f0a-3548-4011-8a47-58cbecf17275
-- title:
--   Real
-- statement:
--   Definitions and structural lemmas for Real, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Real.lean

module
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
namespace ProbabilityTheory
open Real
open scoped Classical
variable {ι : Type*} [Fintype ι]
def mvRealBeta (b : ι → ℝ) : ℝ :=
  (∏ i, Gamma (b i)) / Gamma (∑ i, b i)
def mvRealBetaDomain : Set (ι → ℝ) :=
  {b | ∀ i, 0 < b i}
end ProbabilityTheory
end


