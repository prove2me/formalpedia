-- Prove2me | Definitions.hex_ca.hex_93.Def_EffectiveFaltingsCosets_Arithmetic_VojtaInequality_EffectiveForm_vojtaBound
-- name    : EffectiveFaltingsCosets_Arithmetic_VojtaInequality_EffectiveForm_vojtaBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:52.430283+00:00
-- url     : https://prove2.me/theorems/ca93f0da-bff6-5569-9043-35bd1820c33d
-- title:
--   Vojta bound
-- statement:
--   The base bound iterated through the jump operation seven times.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:376

import Mathlib
import Definitions.hex_81.hex_a8.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_jump
import Definitions.hex_1e.hex_76.Def_EffectiveFaltingsCosets_Arithmetic_VojtaInequality_EffectiveForm_baseBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace Arithmetic.VojtaInequality.EffectiveForm

def vojtaBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[7] (baseBound B blockSize)


