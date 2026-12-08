-- Prove2me | Definitions.hex_8b.hex_65.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_coord
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_coord
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:58.075333+00:00
-- url     : https://prove2.me/theorems/8b6500f1-ba4e-527f-92d3-feb2707817d4
-- title:
--   Homogeneous coordinate in the fraction field
-- statement:
--   The image of the $i$-th variable in the fraction field of the variety's coordinate ring.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:46

import Mathlib
import Definitions.hex_a5.hex_fc.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_FracField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
namespace ProjVariety
variable {k : Type} [Field k] (V : ProjVariety k)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))


