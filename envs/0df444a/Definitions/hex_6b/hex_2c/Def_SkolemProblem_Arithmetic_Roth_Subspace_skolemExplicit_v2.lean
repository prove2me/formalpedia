-- Prove2me | Definitions.hex_6b.hex_2c.Def_SkolemProblem_Arithmetic_Roth_Subspace_skolemExplicit_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_skolemExplicit_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:24.987655+00:00
-- url     : https://prove2.me/theorems/6b2c23a1-0598-5975-a857-7b21ac3d4d02
-- title:
--   Explicit Skolem bound function
-- statement:
--   An explicit, very fast-growing function of $N$ and $M$ built from factorials, powers and a tower of exponentials.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:94

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ Common.AbcStatement.tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P


