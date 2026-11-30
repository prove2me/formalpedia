-- Prove2me | Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:19:25.876088+00:00
-- url     : https://prove2.me/theorems/7a57682d-afa1-58ff-816d-efc89a6bb90e
-- title:
--   Design Exists Des
-- statement:
--   Definitions and structural lemmas for Design Exists Des, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/DesignExistsDes.lean

import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Pk
abbrev Des (𝒞 : FamClass) (C0 : ℝ) : FamClass :=
  fun Fm => ((𝒞 Fm ∧ DGamSmooth Fm) ∧ TwGood Fm) ∧ (∃ CH : ℝ, ChosenE Fm C0 CH) ∧ TuSize Fm ∧ DGamSize Fm
abbrev WithSm (𝒞 : FamClass) : FamClass := fun Fm => 𝒞 Fm ∧ DGamSmooth Fm
end Formalism.MainNotions
end


