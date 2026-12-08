-- Prove2me | Definitions.hex_44.hex_01.Def_EffectiveFaltingsCosets_Arithmetic_VojtaEffective_vojtaConst
-- name    : EffectiveFaltingsCosets_Arithmetic_VojtaEffective_vojtaConst
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:09.056043+00:00
-- url     : https://prove2.me/theorems/440125da-1c59-5ea7-ae6f-bda0467353c6
-- title:
--   Vojta constant
-- statement:
--   The Vojta bound instantiated with the zero constant and the block size.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:384

import Mathlib
import Definitions.hex_73.hex_c8.Def_Common_Arithmetic_BoundConstants_constantZero
import Definitions.hex_ca.hex_93.Def_EffectiveFaltingsCosets_Arithmetic_VojtaInequality_EffectiveForm_vojtaBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace Arithmetic.VojtaEffective
open Arithmetic Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm

def vojtaConst : ℕ → ℕ := vojtaBound Common.Arithmetic.BoundConstants.constantZero blockSize


