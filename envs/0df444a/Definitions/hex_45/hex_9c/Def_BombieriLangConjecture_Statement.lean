-- Prove2me | Definitions.hex_45.hex_9c.Def_BombieriLangConjecture_Statement
-- name    : BombieriLangConjecture_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:04.590478+00:00
-- url     : https://prove2.me/theorems/459c7b69-874b-5b43-ae3e-b1420d013fdf
-- title:
--   Bombieri Lang conjecture (combined statement)
-- statement:
--   The conjunction of the Bombieri Lang conjecture with bound and the Lang Vojta finiteness statements.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:223

import Mathlib
import Definitions.hex_80.hex_a5.Def_BombieriLangConjecture_BombieriLangBound
import Definitions.hex_42.hex_54.Def_BombieriLangConjecture_LangVojtaFiniteness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture

def Statement : Prop :=
  BombieriLangBound ∧ LangVojtaFiniteness


