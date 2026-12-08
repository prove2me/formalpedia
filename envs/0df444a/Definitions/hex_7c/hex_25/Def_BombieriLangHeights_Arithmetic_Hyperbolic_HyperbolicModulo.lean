-- Prove2me | Definitions.hex_7c.hex_25.Def_BombieriLangHeights_Arithmetic_Hyperbolic_HyperbolicModulo
-- name    : BombieriLangHeights_Arithmetic_Hyperbolic_HyperbolicModulo
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:51.537086+00:00
-- url     : https://prove2.me/theorems/7c25e56d-d9cf-5de5-b22f-0be893ed133e
-- title:
--   Hyperbolic modulo a set
-- statement:
--   Holds when any two points of $S$ joined by chains of arbitrarily small length are proportional or both lie in a set $\Delta$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:242

import Mathlib
import Definitions.hex_01.hex_f5.Def_BombieriLangHeights_Arithmetic_Hyperbolic_Chain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
open Metric Set Filter Topology
namespace Arithmetic.Hyperbolic
variable {N : ℕ}

def HyperbolicModulo (S Δ : Set (Space N)) : Prop := ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, Chain S L p q) →
  (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)


