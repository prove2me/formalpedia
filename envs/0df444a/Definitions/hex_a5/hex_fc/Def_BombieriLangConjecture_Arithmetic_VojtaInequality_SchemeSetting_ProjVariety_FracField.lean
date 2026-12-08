-- Prove2me | Definitions.hex_a5.hex_fc.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_FracField
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_FracField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:46.585559+00:00
-- url     : https://prove2.me/theorems/a5fc4eb8-f261-5bfe-842a-93571e9d5c3d
-- title:
--   Fraction field of a projective variety's coordinate ring
-- statement:
--   The fraction field of the quotient of the polynomial ring by the defining prime ideal of a projective variety.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:44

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

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)


