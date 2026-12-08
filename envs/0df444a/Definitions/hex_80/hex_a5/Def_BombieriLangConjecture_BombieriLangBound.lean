-- Prove2me | Definitions.hex_80.hex_a5.Def_BombieriLangConjecture_BombieriLangBound
-- name    : BombieriLangConjecture_BombieriLangBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:35.531618+00:00
-- url     : https://prove2.me/theorems/80a5e609-db04-5857-ade5-9955101ac775
-- title:
--   Bombieri Lang conjecture with bound
-- statement:
--   Conjunction of the Bombieri Lang conjecture and its effective form with bounds given by an Ackermann function.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:217

import Mathlib
import Definitions.hex_1b.hex_35.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_BombieriLangWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture

def BombieriLangBound : Prop :=
  Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ∧ Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith fun g => ack 17 (g + 5)


