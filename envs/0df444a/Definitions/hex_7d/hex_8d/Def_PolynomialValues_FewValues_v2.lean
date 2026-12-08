-- Prove2me | Definitions.hex_7d.hex_8d.Def_PolynomialValues_FewValues_v2
-- name    : PolynomialValues_FewValues_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:57.098734+00:00
-- url     : https://prove2.me/theorems/7d8d89fd-37e4-5736-98b9-fac36849b06f
-- title:
--   Few values conjecture
-- statement:
--   The statement that the few-values property holds for binary polynomials bounded below.
-- source:
--   alpo.ge/statements_only, PolynomialValues.lean:47

import Mathlib
import Definitions.hex_2b.hex_4a.Def_PolynomialValues_Arithmetic_Deduction_BinaryValues_FewIfBelow_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialValues

def FewValues : Prop :=
  Arithmetic.Deduction.BinaryValues.FewIfBelow


