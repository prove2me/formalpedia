-- Prove2me | Definitions.hex_18.hex_a2.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_singleBound_v2
-- name    : EffectiveSubspace_Arithmetic_Roth_Subspace_singleBound_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:20.2732+00:00
-- url     : https://prove2.me/theorems/18a21092-c44e-51a4-af83-da615ea28067
-- title:
--   Explicit single-exponential bound
-- statement:
--   An explicit natural number, a power of two, in terms of $n$, $R$, $d$ and $t$.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:50

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveSubspace
namespace Arithmetic.Roth.Subspace

def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))


