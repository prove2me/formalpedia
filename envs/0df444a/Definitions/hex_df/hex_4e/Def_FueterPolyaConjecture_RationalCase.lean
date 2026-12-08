-- Prove2me | Definitions.hex_df.hex_4e.Def_FueterPolyaConjecture_RationalCase
-- name    : FueterPolyaConjecture_RationalCase
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:17:53.195046+00:00
-- url     : https://prove2.me/theorems/df4e4cbd-ecfe-5dfe-8788-856dcd286881
-- title:
--   Fueter-Polya rational case
-- statement:
--   The rational statement taken with the explicit number of terms constant.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:276

import Mathlib
import Definitions.hex_4b.hex_b4.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_termsConst
import Definitions.hex_6d.hex_3a.Def_FueterPolyaConjecture_RationalStatement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture

def RationalCase : Prop :=
  RationalStatement Arithmetic.Deduction.RationalValues.termsConst


