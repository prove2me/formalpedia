-- Prove2me | Definitions.hex_49.hex_87.Def_PolynomialValues_Statement_v2
-- name    : PolynomialValues_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:31.166569+00:00
-- url     : https://prove2.me/theorems/49875e2c-4d1a-5f1a-9804-e83530075b6f
-- title:
--   Polynomial values conjecture
-- statement:
--   The conjunction of the few-values statement and the sector statements.
-- source:
--   alpo.ge/statements_only, PolynomialValues.lean:53

import Mathlib
import Definitions.hex_7d.hex_8d.Def_PolynomialValues_FewValues_v2
import Definitions.hex_3f.hex_26.Def_PolynomialValues_Sectors_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialValues

def Statement : Prop :=
  FewValues ∧ Sectors


