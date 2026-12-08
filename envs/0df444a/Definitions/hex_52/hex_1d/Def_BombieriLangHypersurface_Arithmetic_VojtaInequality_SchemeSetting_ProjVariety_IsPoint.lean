-- Prove2me | Definitions.hex_52.hex_1d.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_IsPoint
-- name    : BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_IsPoint
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:44.482673+00:00
-- url     : https://prove2.me/theorems/521dcbc3-0467-5ce5-a623-479dc798d196
-- title:
--   Point of a projective variety over a field
-- statement:
--   A predicate on a nonzero coordinate vector over a field $F$ that holds when every polynomial in the defining ideal vanishes on it.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:52

import Mathlib
import Definitions.hex_34.hex_07.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
namespace ProjVariety
variable {k : Type} [Field k] (V : ProjVariety k)

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0


