-- Prove2me | Definitions.hex_25.hex_55.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_FracField
-- name    : BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_FracField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:49.95924+00:00
-- url     : https://prove2.me/theorems/255557cc-7b3e-51c4-8315-63a42d9c3653
-- title:
--   Fraction field of a projective variety's coordinate ring
-- statement:
--   The fraction field of the quotient of the polynomial ring by the defining prime ideal of a projective variety.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:44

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

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)


