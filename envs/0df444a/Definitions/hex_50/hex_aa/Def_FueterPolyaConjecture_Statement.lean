-- Prove2me | Definitions.hex_50.hex_aa.Def_FueterPolyaConjecture_Statement
-- name    : FueterPolyaConjecture_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:21:38.413486+00:00
-- url     : https://prove2.me/theorems/50aa85ac-f451-5e00-ac11-9dcce23a86d6
-- title:
--   Fueter-Polya statement
-- statement:
--   The conjunction of the integer statement and the rational case.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:279

import Mathlib
import Definitions.hex_1f.hex_2b.Def_FueterPolyaConjecture_IntegerStatement
import Definitions.hex_df.hex_4e.Def_FueterPolyaConjecture_RationalCase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture

def Statement : Prop :=
  IntegerStatement ∧ RationalCase


