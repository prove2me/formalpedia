-- Prove2me | Definitions.hex_83.hex_8c.Def_LeanPool_Copula_CDF_Bounds
-- name    : LeanPool_Copula_CDF_Bounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:42:24.932823+00:00
-- url     : https://prove2.me/theorems/838c7fef-bef2-4f73-a5c6-00e39255d120
-- title:
--   Bounds
-- statement:
--   Definitions and structural lemmas for Bounds, from Marcus Rockel; Gaëtan Serré; Rémy Degenne; LeanPool contributors's pinned Finite-dimensional copulas and Sklar’s theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Copula/CDF/Bounds.lean

module
public import Definitions.hex_bb.hex_dd.Def_LeanPool_Copula_CDF
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory Set
open scoped unitInterval BigOperators
namespace ProbabilityTheory.Copula
variable {d : ℕ}
end ProbabilityTheory.Copula


