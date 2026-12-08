-- Prove2me | Definitions.hex_19.hex_a7.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_coord
-- name    : BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_coord
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:44.562033+00:00
-- url     : https://prove2.me/theorems/19a76610-764a-5d40-99fe-b7359c7ddd82
-- title:
--   Homogeneous coordinate in the fraction field
-- statement:
--   The image of the $i$-th variable in the fraction field of the variety's coordinate ring.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:46

import Mathlib
import Definitions.hex_25.hex_55.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_FracField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
namespace ProjVariety
variable {k : Type} [Field k] (V : ProjVariety k)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))


