-- Prove2me | Definitions.hex_e9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselSideBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselSideBoundStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:38:58.567052+00:00
-- url     : https://prove2.me/theorems/e9e97758-a9de-5343-a46f-964d4f88c762
-- title:
--   Isometric Bessel Side Bound Statement
-- statement:
--   Definitions and structural lemmas for Isometric Bessel Side Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsometricBesselSideBoundStatement.lean

import Mathlib
import Definitions.hex_50.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselSideBound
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


