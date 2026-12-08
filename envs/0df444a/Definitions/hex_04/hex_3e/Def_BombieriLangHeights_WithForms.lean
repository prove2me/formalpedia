-- Prove2me | Definitions.hex_04.hex_3e.Def_BombieriLangHeights_WithForms
-- name    : BombieriLangHeights_WithForms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:27.035854+00:00
-- url     : https://prove2.me/theorems/043ec772-0090-59b7-82c7-e147af09eff6
-- title:
--   Bombieri-Lang heights, forms part
-- statement:
--   The conjunction of a Lang-Vojta statement with an Ackermann bound and the claim that logarithmic forms are divisorial.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:415

import Mathlib
import Definitions.hex_06.hex_f4.Def_BombieriLangHeights_Arithmetic_DivisorialModels_LangVojtaWith
import Definitions.hex_2a.hex_53.Def_BombieriLangHeights_LogFormsAreDivisorial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights

def WithForms : Prop :=
  (Arithmetic.DivisorialModels.LangVojtaWith fun g => ack 17 (g + 5)) ∧ LogFormsAreDivisorial


