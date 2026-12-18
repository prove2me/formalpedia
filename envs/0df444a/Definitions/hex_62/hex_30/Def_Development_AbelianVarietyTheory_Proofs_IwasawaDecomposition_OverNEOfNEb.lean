-- Prove2me | Definitions.hex_62.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OverNEOfNEb
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OverNEOfNEb
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T09:15:25.242915+00:00
-- url     : https://prove2.me/theorems/62300bd5-cbdd-5975-8eee-d805656f32e7
-- title:
--   Over NEOf NEb
-- statement:
--   Definitions and structural lemmas for Over NEOf NEb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OverNEOfNEb.lean

import Mathlib
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_68.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinkedBundlePropertyAfterLargeBaseCoreProperty
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
namespace GlobalTheory.Mem.AtPtTransport
variable {hL : GlobalTheory.Published.LocalLanglandsGL}
end GlobalTheory.Mem.AtPtTransport


