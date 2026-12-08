-- Prove2me | Definitions.hex_0e.hex_fa.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_BombieriLang
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_BombieriLang
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:25.676231+00:00
-- url     : https://prove2.me/theorems/0efac2e4-24af-5070-b131-28c9eb8df4f1
-- title:
--   Bombieri Lang conjecture
-- statement:
--   Asserts that for a projective variety over a number field with function field of general type, the points over any number field extension are not Zariski dense.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:105

import Mathlib
import Definitions.hex_1c.hex_89.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_PointsNotDense
import Definitions.hex_f0.hex_46.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_functionField
import Definitions.hex_43.hex_c9.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsGeneralType

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial Module

def BombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), 0 < n →
    Common.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense F


