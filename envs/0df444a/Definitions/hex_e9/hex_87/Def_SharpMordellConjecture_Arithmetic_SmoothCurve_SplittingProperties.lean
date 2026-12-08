-- Prove2me | Definitions.hex_e9.hex_87.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SplittingProperties
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_SplittingProperties
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:27.703384+00:00
-- url     : https://prove2.me/theorems/e987c289-66e6-5076-8fda-030dbe73e4af
-- title:
--   Splitting properties
-- statement:
--   A statement that any split of a pair has size equal to the degree, and that some extension of fields admits a split of that size.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:578

import Mathlib
import Definitions.hex_1e.hex_f4.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_Split
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

def SplittingProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
  [Algebra F E], (∀ n, P.Split E n → n = P.degree) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
    (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'), Nonempty (P.Split E' P.degree)


