-- Prove2me | Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
-- name    : SoberonConvexBody_WulffVolume
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:07:35.815046+00:00
-- url     : https://prove2.me/theorems/5be681e6-7ccc-5dff-a609-ce2a05ebc83a
-- title:
--   Wulff Volume
-- statement:
--   Definitions and structural lemmas for Wulff Volume, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise
end SoberonConvexBody


