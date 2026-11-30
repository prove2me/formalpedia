-- Prove2me | Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
-- name    : ErdosPaperI_FiniteLPDuality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:09:57.572924+00:00
-- url     : https://prove2.me/theorems/a5424c37-4f06-4ab7-8568-d0fb7d08b82e
-- title:
--   Finite LPDuality
-- statement:
--   Definitions and structural lemmas for Finite LPDuality, from Juan Pablo Traverso Gianini (jtraverso/erdos81-fractional-split-profiles; see pinned Apache-2.0 LICENSE and source headers)'s pinned Fractional triangle packings in split graphs (Erdos Problem 81, Paper I) and finite LP duality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators InnerProductSpace
open Finset
namespace FiniteLP
noncomputable def col {ι κ : Type*} [Fintype ι] (N : ι → κ → ℝ) (j : κ) :
    EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm (fun i => N i j)
noncomputable def toE {ι : Type*} [Fintype ι] (f : ι → ℝ) : EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm f
end FiniteLP


