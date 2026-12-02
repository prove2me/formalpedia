-- Prove2me | Definitions.hex_41.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsNonzeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsNonzeroStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:07:11.025004+00:00
-- url     : https://prove2.me/theorems/413c8558-22fa-5ab4-a652-bce29e1a2b6c
-- title:
--   Bessel Gap Exists Nonzero Statement
-- statement:
--   Definitions and structural lemmas for Bessel Gap Exists Nonzero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselGapExistsNonzeroStatement.lean

import Mathlib
import Definitions.hex_03.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsNonzero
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


