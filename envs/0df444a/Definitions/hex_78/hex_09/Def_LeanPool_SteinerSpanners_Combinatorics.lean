-- Prove2me | Definitions.hex_78.hex_09.Def_LeanPool_SteinerSpanners_Combinatorics
-- name    : LeanPool_SteinerSpanners_Combinatorics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T05:46:56.353027+00:00
-- url     : https://prove2.me/theorems/7809a872-ccc2-4a90-8855-6be3dc103fd1
-- title:
--   Combinatorics
-- statement:
--   Definitions and structural lemmas for Combinatorics, from Goran Zuzic; David P. Woodruff; Vahab Mirrokni; LeanPool contributors's pinned Polynomial lower bounds for high-dimensional Steiner spanners development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/SteinerSpanners/Combinatorics.lean

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Definitions.hex_3d.hex_0f.Def_LeanPool_SteinerSpanners_Defs
public import Definitions.hex_53.hex_2f.Def_LeanPool_SteinerSpanners_Glue
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped ENNReal
open HighDimSteinerSpanners
namespace HighDimSteinerSpanners.Proofs.Combinatorics
end HighDimSteinerSpanners.Proofs.Combinatorics


