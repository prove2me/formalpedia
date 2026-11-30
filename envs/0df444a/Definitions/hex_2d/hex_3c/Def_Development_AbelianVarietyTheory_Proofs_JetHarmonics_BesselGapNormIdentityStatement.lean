-- Prove2me | Definitions.hex_2d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapNormIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapNormIdentityStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:05:09.754081+00:00
-- url     : https://prove2.me/theorems/2d3c8301-b552-592c-be5d-3234752a266c
-- title:
--   Bessel Gap Norm Identity Statement
-- statement:
--   Definitions and structural lemmas for Bessel Gap Norm Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselGapNormIdentityStatement.lean

import Mathlib
import Definitions.hex_5c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapNormIdentity
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


