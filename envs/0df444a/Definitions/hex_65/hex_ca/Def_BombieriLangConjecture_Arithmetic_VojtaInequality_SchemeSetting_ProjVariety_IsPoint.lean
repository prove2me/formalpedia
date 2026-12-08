-- Prove2me | Definitions.hex_65.hex_ca.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_IsPoint
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_IsPoint
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:52.021483+00:00
-- url     : https://prove2.me/theorems/65ca278d-7dc4-5862-abc1-0d383b87525e
-- title:
--   Point of a projective variety over a field
-- statement:
--   A predicate on a nonzero coordinate vector over a field $F$ that holds when every polynomial in the defining ideal vanishes on it.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:52

import Mathlib
import Definitions.hex_94.hex_b4.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
namespace ProjVariety
variable {k : Type} [Field k] (V : ProjVariety k)

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0


