-- Prove2me | Definitions.hex_9c.hex_40.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_functionField
-- name    : BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_functionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:53.503778+00:00
-- url     : https://prove2.me/theorems/9c40a57f-8528-5166-8da6-9505f9a8d110
-- title:
--   Function field of a projective variety
-- statement:
--   The subfield generated over $k$ by ratios $x_i/x_j$ of homogeneous coordinates with $x_j$ not in the defining ideal.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:49

import Mathlib
import Definitions.hex_19.hex_a7.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_coord

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
namespace ProjVariety
variable {k : Type} [Field k] (V : ProjVariety k)

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}


