-- Prove2me | Definitions.hex_c1.hex_36.Def_Common_Arithmetic_BoundConstants_derivativeConstant
-- name    : Common_Arithmetic_BoundConstants_derivativeConstant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:15.646945+00:00
-- url     : https://prove2.me/theorems/c136c477-5050-5010-ac39-66a3ad730cc9
-- title:
--   Derivative constant
-- statement:
--   The composition of the $H$ constant with the $C$ constant with the $M$ constant, built from $D$ and $P$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:349 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib
import Definitions.hex_66.hex_32.Def_Common_Arithmetic_BoundConstants_constantC
import Definitions.hex_57.hex_6f.Def_Common_Arithmetic_BoundConstants_constantH
import Definitions.hex_ed.hex_0d.Def_Common_Arithmetic_BoundConstants_constantM

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.BoundConstants

def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))


