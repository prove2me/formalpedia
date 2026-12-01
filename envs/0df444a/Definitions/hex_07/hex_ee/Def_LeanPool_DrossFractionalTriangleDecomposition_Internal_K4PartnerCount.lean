-- Prove2me | Definitions.hex_07.hex_ee.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4PartnerCount
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_K4PartnerCount
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:24:50.446964+00:00
-- url     : https://prove2.me/theorems/07ee987b-dbef-5e5d-bc63-e94d4b65537e
-- title:
--   K4 Partner Count
-- statement:
--   Definitions and structural lemmas for K4 Partner Count, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/K4PartnerCount.lean

module
public import Definitions.hex_4a.hex_50.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TriangleWeight
public import Aesop
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
end LeanPool.DrossFractionalTriangleDecomposition


