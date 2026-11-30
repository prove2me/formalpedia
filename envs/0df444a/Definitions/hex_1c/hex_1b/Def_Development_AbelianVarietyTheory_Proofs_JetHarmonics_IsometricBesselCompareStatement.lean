-- Prove2me | Definitions.hex_1c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselCompareStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselCompareStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:05:42.136815+00:00
-- url     : https://prove2.me/theorems/1c1bd0c4-679c-5cc2-8696-103c466d7287
-- title:
--   Isometric Bessel Compare Statement
-- statement:
--   Definitions and structural lemmas for Isometric Bessel Compare Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsometricBesselCompareStatement.lean

import Mathlib
import Definitions.hex_c7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselCompare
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


