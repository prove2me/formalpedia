-- Prove2me | Definitions.hex_d5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzRapidDecayColumn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzRapidDecayColumn
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:29:30.723797+00:00
-- url     : https://prove2.me/theorems/d59f0c4c-7142-576b-93b0-8aa45fb541b3
-- title:
--   Schwartz Rapid Decay Column
-- statement:
--   Definitions and structural lemmas for Schwartz Rapid Decay Column, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzRapidDecayColumn.lean

import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical MeasureTheory NumberField
namespace GlobalTheory.JSW
open GlobalTheory.CuspRep
end GlobalTheory.JSW


