-- Prove2me | Definitions.hex_2b.hex_4a.Def_PolynomialValues_Arithmetic_Deduction_BinaryValues_FewIfBelow_v2
-- name    : PolynomialValues_Arithmetic_Deduction_BinaryValues_FewIfBelow_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:07.412422+00:00
-- url     : https://prove2.me/theorems/2b4a878f-7ad1-560d-8ddd-a5f5c86cea06
-- title:
--   Few values when bounded below
-- statement:
--   The statement that every binary polynomial whose integer values are bounded below takes few values in the Landau sense.
-- source:
--   alpo.ge/statements_only, PolynomialValues.lean:22

import Mathlib
import Definitions.hex_22.hex_31.Def_PolynomialValues_Arithmetic_Deduction_BinaryValues_LandauFew_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialValues
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial

def FewIfBelow : Prop := ∀ f : Common.Arithmetic.Deduction.BinaryValues.BinaryPolynomial, BddBelow (Set.range (Common.Arithmetic.Deduction.BinaryValues.integerEvaluation f)) → LandauFew f


