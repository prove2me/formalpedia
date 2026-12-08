-- Prove2me | Definitions.hex_a9.hex_e0.Def_SkolemProblem_Arithmetic_Roth_Subspace_signsExplicit_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_signsExplicit_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:34.097477+00:00
-- url     : https://prove2.me/theorems/a9e04962-6deb-5a76-903f-db8a38795717
-- title:
--   Explicit positivity bound
-- statement:
--   An explicit function of $k$ and $H$ given by an iterated exponential of height 7 applied to $k!+H+490$.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:166

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)


