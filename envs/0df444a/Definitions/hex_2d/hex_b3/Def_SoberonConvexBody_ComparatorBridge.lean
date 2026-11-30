-- Prove2me | Definitions.hex_2d.hex_b3.Def_SoberonConvexBody_ComparatorBridge
-- name    : SoberonConvexBody_ComparatorBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:13:58.589948+00:00
-- url     : https://prove2.me/theorems/2db3f826-21c0-5061-a81f-72c30e81c25f
-- title:
--   Comparator Bridge
-- statement:
--   Definitions and structural lemmas for Comparator Bridge, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ComparatorBridge.lean

import Definitions.hex_30.hex_c9.Def_SoberonConvexBody_Main
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
def rawCell
    (u : Fin 4 → E4) (t : Fin 4 → ℝ) (s : Fin 4 → Bool) : Set E4 :=
  {x : E4 |
    ∀ i,
      if s i then
        t i ≤ inner ℝ x (u i)
      else
        inner ℝ x (u i) < t i}
def normalizedCfg (u : Fin 4 → E4) (t : Fin 4 → ℝ) : HyperplaneCfg where
  normal i := (‖u i‖)⁻¹ • u i
  offset i := t i / ‖u i‖
end SoberonConvexBody


