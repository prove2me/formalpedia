-- Prove2me | Definitions.hex_40.hex_0b.Def_EffectiveMordellSharp_Arithmetic_D_SuperellipticCondition
-- name    : EffectiveMordellSharp_Arithmetic_D_SuperellipticCondition
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:14.160115+00:00
-- url     : https://prove2.me/theorems/400bbaff-4ecc-5427-80a7-21890b146759
-- title:
--   Superelliptic condition
-- statement:
--   A predicate on $N$ and $m$: $N\ge 2$ and there is $a$ with $a(N-1)\ge 3$ and $m=aN$ or $m+1=aN$.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:26

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp
namespace Arithmetic.D
open NumberField Polynomial
variable {F : Type} [Field F]

def SuperellipticCondition (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)


