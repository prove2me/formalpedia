-- Prove2me | Definitions.hex_1f.hex_2b.Def_FueterPolyaConjecture_IntegerStatement
-- name    : FueterPolyaConjecture_IntegerStatement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:03.780559+00:00
-- url     : https://prove2.me/theorems/1f2bb4f6-8d67-5491-bc65-3ae4e1b1a9df
-- title:
--   Fueter-Polya integer statement
-- statement:
--   The conjunction of three statements: the quadratic pairing polynomials are unique, no polynomial is onto the naturals on integer pairs, and none pairs the integers.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:267

import Mathlib
import Definitions.hex_36.hex_16.Def_FueterPolyaConjecture_Arithmetic_Deduction_BinaryValues_NoIntPairing_v2
import Definitions.hex_c4.hex_96.Def_FueterPolyaConjecture_Arithmetic_Deduction_BinaryValues_NotOntoNat_v2
import Definitions.hex_74.hex_df.Def_FueterPolyaConjecture_Arithmetic_Deduction_BinaryValues_PairingUnique

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture

def IntegerStatement : Prop :=
  Arithmetic.Deduction.BinaryValues.PairingUnique ∧
  Arithmetic.Deduction.BinaryValues.NotOntoNat ∧
  Arithmetic.Deduction.BinaryValues.NoIntPairing


