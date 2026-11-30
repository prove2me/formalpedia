-- Prove2me | Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCayleySideBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCayleySideBoundStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:16:52.703383+00:00
-- url     : https://prove2.me/theorems/6881ea00-7e27-5c5f-8fe8-552894cf90c4
-- title:
--   Bessel Cayley Side Bound Statement
-- statement:
--   Definitions and structural lemmas for Bessel Cayley Side Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselCayleySideBoundStatement.lean

import Mathlib
import Definitions.hex_ae.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCayleySideBound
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


