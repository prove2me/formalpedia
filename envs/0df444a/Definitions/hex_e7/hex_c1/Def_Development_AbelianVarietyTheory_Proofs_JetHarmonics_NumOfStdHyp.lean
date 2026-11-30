-- Prove2me | Definitions.hex_e7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumOfStdHyp
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumOfStdHyp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:18:25.622055+00:00
-- url     : https://prove2.me/theorems/e7c1463e-6d3b-5968-94ee-e4205a86ce3c
-- title:
--   Num Of Std Hyp
-- statement:
--   Definitions and structural lemmas for Num Of Std Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NumOfStdHyp.lean

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S.ThB
namespace GlobalTheory.BpStdNum
section
variable {k r : ℕ} {lam : Fin (2 * r + k + 1) → ℝ} {u : ℕ → ℝ}
end
end GlobalTheory.BpStdNum


