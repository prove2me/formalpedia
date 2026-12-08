-- Prove2me | Definitions.hex_2a.hex_ca.Def_SzpiroConjecture_Statement
-- name    : SzpiroConjecture_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:06.810013+00:00
-- url     : https://prove2.me/theorems/2aca98cc-403e-5968-9f7d-af9afcae5389
-- title:
--   Szpiro conjecture statement
-- statement:
--   The conjunction of the number field version, computability of its constant, and the version over the rationals.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:188

import Mathlib
import Definitions.hex_e0.hex_c2.Def_SzpiroConjecture_ConstantComputable_v2
import Definitions.hex_07.hex_56.Def_SzpiroConjecture_OverField
import Definitions.hex_ee.hex_41.Def_SzpiroConjecture_OverRationals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture

def Statement : Prop :=
  OverField ∧
  ConstantComputable ∧
  OverRationals


