-- Prove2me | Definitions.hex_fb.hex_2a.Def_VojtaConjecture_Arithmetic_VojtaInequality_SharpForm_fiveExponentials
-- name    : VojtaConjecture_Arithmetic_VojtaInequality_SharpForm_fiveExponentials
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:30.858486+00:00
-- url     : https://prove2.me/theorems/fb2a80be-8848-50c2-b504-20f6c4c25bcb
-- title:
--   Five-fold tower bound
-- statement:
--   A numeric bound defined from $b$ as a tower of five twos applied to $10^{16}(b+1)^5$.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:252

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
namespace Arithmetic.VojtaInequality.SharpForm

def fiveExponentials (b : ℕ) : ℕ := Common.AbcStatement.tower 5 (10 ^ 16 * (b + 1) ^ 5)


