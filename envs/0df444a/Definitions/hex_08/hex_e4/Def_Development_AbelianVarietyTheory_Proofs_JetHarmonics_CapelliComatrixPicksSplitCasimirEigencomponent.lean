-- Prove2me | Definitions.hex_08.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliComatrixPicksSplitCasimirEigencomponent
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliComatrixPicksSplitCasimirEigencomponent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:04:25.453551+00:00
-- url     : https://prove2.me/theorems/08e4a293-bab2-4dcc-8af9-204bf43100a3
-- title:
--   Capelli Comatrix Picks Split Casimir Eigencomponent
-- statement:
--   Definitions and structural lemmas for Capelli Comatrix Picks Split Casimir Eigencomponent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliComatrixPicksSplitCasimirEigencomponent.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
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
namespace GlobalTheory.ComatrixEigen
open Formalism.REAL
end GlobalTheory.ComatrixEigen
namespace GlobalTheory
end GlobalTheory


