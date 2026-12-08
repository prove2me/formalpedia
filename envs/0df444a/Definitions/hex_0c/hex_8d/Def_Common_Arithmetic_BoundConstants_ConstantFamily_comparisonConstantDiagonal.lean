-- Prove2me | Definitions.hex_0c.hex_8d.Def_Common_Arithmetic_BoundConstants_ConstantFamily_comparisonConstantDiagonal
-- name    : Common_Arithmetic_BoundConstants_ConstantFamily_comparisonConstantDiagonal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:25.423751+00:00
-- url     : https://prove2.me/theorems/0c8ddd66-8944-5c72-823b-7a0fca70cb17
-- title:
--   Diagonal comparison constant
-- statement:
--   The comparison constant evaluated at $(k^2,k,k)$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:335 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib
import Definitions.hex_e0.hex_47.Def_Common_Arithmetic_BoundConstants_ConstantFamily_comparisonConstant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.BoundConstants.ConstantFamily

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k


