-- Prove2me | Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
-- name    : SeveralComplexVariables_CauchyEstimates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:30:11.782862+00:00
-- url     : https://prove2.me/theorems/ff2757d7-4091-5ae0-bba4-5531494eab3f
-- title:
--   Cauchy Estimates
-- statement:
--   Definitions and structural lemmas for Cauchy Estimates, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyEstimates.lean

module
public import Mathlib.Analysis.Complex.Liouville
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Complex Function Metric Set
open scoped Classical
namespace SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
end SeveralComplexVariables
end


