-- Prove2me | Definitions.hex_f0.hex_46.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_functionField
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_functionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:54.836753+00:00
-- url     : https://prove2.me/theorems/f0461630-2685-5355-b2ad-488ed748b261
-- title:
--   Function field of a projective variety
-- statement:
--   The subfield generated over $k$ by ratios $x_i/x_j$ of homogeneous coordinates with $x_j$ not in the defining ideal.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:49

import Mathlib
import Definitions.hex_8b.hex_65.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_coord

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
namespace ProjVariety
variable {k : Type} [Field k] (V : ProjVariety k)

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}


