-- Prove2me | Definitions.hex_ef.hex_8f.Def_VojtaConjecture_Arithmetic_VojtaInequality_SharpForm_threeFold
-- name    : VojtaConjecture_Arithmetic_VojtaInequality_SharpForm_threeFold
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:20.970575+00:00
-- url     : https://prove2.me/theorems/ef8f9887-d9eb-5032-8b4b-cfbcdc9ef79e
-- title:
--   Three-fold tower bound
-- statement:
--   A numeric bound defined from $b$ and $j$ as a tower of three twos applied to an expression in $(j+2)$ and $(b+1)^5$.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:262

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.VojtaInequality.SharpForm
open NumberField Module

def threeFold (b j : ℕ) : ℕ := Common.AbcStatement.tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))


