-- Prove2me | Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
-- name    : Hadamard_ZeroCounting
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:20:59.430202+00:00
-- url     : https://prove2.me/theorems/9e4c43f5-42f2-493e-b685-4ddba72d9bad
-- title:
--   Zero Counting
-- statement:
--   Definitions and structural lemmas for Zero Counting, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroCounting.lean

import Mathlib.Analysis.Complex.JensenFormula
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
namespace Hadamard
namespace ZeroCounting
open Metric MeromorphicOn
noncomputable def orderAux (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  if r > 0 ∧ maxModulus f r > 1 then
    Real.log (Real.log (maxModulus f r)) / Real.log r
  else 0
end ZeroCounting
end Hadamard


