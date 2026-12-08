-- Prove2me | Definitions.hex_13.hex_fd.Def_SharpMordellConjecture_SharpInequality
-- name    : SharpMordellConjecture_SharpInequality
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:07:53.689107+00:00
-- url     : https://prove2.me/theorems/13fdfbe6-564c-5c47-9738-adf6c3ad0b73
-- title:
--   Sharp inequality
-- statement:
--   A conjunction of the existence of the height of $\psi$, the sharp Mordell inequality for all families, and finiteness of bad primes.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:752

import Mathlib
import Definitions.hex_dd.hex_61.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_FiniteBad
import Definitions.hex_da.hex_6a.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PsiExists
import Definitions.hex_34.hex_9a.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellAll

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def SharpInequality : Prop :=
  Arithmetic.SmoothCurve.PsiExists ∧ Arithmetic.SmoothCurve.SharpMordellAll ∧ Arithmetic.SmoothCurve.FiniteBad


