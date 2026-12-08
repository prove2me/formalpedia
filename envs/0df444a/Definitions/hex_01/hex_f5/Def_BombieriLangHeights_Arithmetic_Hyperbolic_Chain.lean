-- Prove2me | Definitions.hex_01.hex_f5.Def_BombieriLangHeights_Arithmetic_Hyperbolic_Chain
-- name    : BombieriLangHeights_Arithmetic_Hyperbolic_Chain
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:35.484348+00:00
-- url     : https://prove2.me/theorems/01f59a16-5fd2-5d95-9d40-5a318855a037
-- title:
--   Chains of holomorphic discs
-- statement:
--   An inductive relation with a length: the trivial chain scales a point by a nonzero constant, and each step adds a holomorphic disc in $S$ and a hyperbolic distance term.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:236

import Mathlib
import Definitions.hex_2a.hex_36.Def_BombieriLangHeights_Arithmetic_Hyperbolic_Space

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
open Metric Set Filter Topology
namespace Arithmetic.Hyperbolic
variable {N : ℕ}

inductive Chain (S : Set (Space N)) : ℝ → Space N → Space N → Prop
  | refl (p : Space N) (c : ℂ) : c ≠ 0 → Chain S 0 p (c • p)
  | step (L : ℝ) (p : Space N) (X : ℂ → Space N) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → Chain S L p (X 0) →
        Chain S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)


