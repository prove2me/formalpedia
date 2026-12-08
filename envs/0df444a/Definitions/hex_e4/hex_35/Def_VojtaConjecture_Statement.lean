-- Prove2me | Definitions.hex_e4.hex_35.Def_VojtaConjecture_Statement
-- name    : VojtaConjecture_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:08:56.345602+00:00
-- url     : https://prove2.me/theorems/e4350969-647f-52af-a0c0-d77b45997535
-- title:
--   Vojta conjecture statement
-- statement:
--   The combined proposition consisting of the explicit tower-bound Vojta statement and the both-degrees Vojta statement.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:384

import Mathlib
import Definitions.hex_29.hex_da.Def_VojtaConjecture_Arithmetic_TowerBounds_vojtaBothDegrees_2
import Definitions.hex_b3.hex_d5.Def_VojtaConjecture_Arithmetic_TowerBounds_vojtaExplicit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture

def Statement : Prop :=
  Arithmetic.TowerBounds.vojtaExplicit ∧
  Arithmetic.TowerBounds.vojtaBothDegrees


