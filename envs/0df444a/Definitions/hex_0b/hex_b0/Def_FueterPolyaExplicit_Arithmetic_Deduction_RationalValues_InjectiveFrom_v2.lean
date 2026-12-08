-- Prove2me | Definitions.hex_0b.hex_b0.Def_FueterPolyaExplicit_Arithmetic_Deduction_RationalValues_InjectiveFrom_v2
-- name    : FueterPolyaExplicit_Arithmetic_Deduction_RationalValues_InjectiveFrom_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:26.152596+00:00
-- url     : https://prove2.me/theorems/0bb00e87-03de-5d20-b214-6a462e939f37
-- title:
--   Injective for odd $n$ beyond a tower
-- statement:
--   A predicate on $z$ saying that for odd $n$ at least a six-fold iterate of $2^x$ at $z$, the map $(x,y)\mapsto x^n+3y^n$ is injective on rational pairs.
-- source:
--   alpo.ge/statements_only, FueterPolyaExplicit.lean:11

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace FueterPolyaExplicit
namespace Arithmetic.Deduction.RationalValues

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n


