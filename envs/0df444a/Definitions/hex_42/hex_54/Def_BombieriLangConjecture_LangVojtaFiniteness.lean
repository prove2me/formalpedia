-- Prove2me | Definitions.hex_42.hex_54.Def_BombieriLangConjecture_LangVojtaFiniteness
-- name    : BombieriLangConjecture_LangVojtaFiniteness
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:10.156843+00:00
-- url     : https://prove2.me/theorems/42546b14-c409-55d6-86df-598ec91a2457
-- title:
--   Lang Vojta finiteness
-- statement:
--   Conjunction of the Lang Vojta statement for generated models and the finiteness statement for hyperbolic varieties.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:220

import Mathlib
import Definitions.hex_b6.hex_23.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_HyperbolicFinite
import Definitions.hex_e8.hex_64.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_Log_LangVojtaGenerated

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture

def LangVojtaFiniteness : Prop :=
  Arithmetic.Hyperbolic.Log.LangVojtaGenerated ∧ Arithmetic.Hyperbolic.HyperbolicFinite


