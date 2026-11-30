-- Prove2me | Definitions.hex_fc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSumDecompositionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSumDecompositionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:27:23.971838+00:00
-- url     : https://prove2.me/theorems/fcfacd9f-e86c-5fd7-a0a9-7aa63913d385
-- title:
--   Bessel Sum Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Bessel Sum Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSumDecompositionStatement.lean

import Mathlib
import Definitions.hex_f5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSumDecomposition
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


