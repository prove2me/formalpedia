-- Prove2me | Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPieceUnitSetLevelSuccEq
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPieceUnitSetLevelSuccEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:31:39.731189+00:00
-- url     : https://prove2.me/theorems/1ed6ea4d-8c68-5212-95c8-f11c844010a8
-- title:
--   Eisenstein Piece Unit Set Level Succ Eq
-- statement:
--   Definitions and structural lemmas for Eisenstein Piece Unit Set Level Succ Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinPieceUnitSetLevelSuccEq.lean

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
import Definitions.hex_ca.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxSumRowLiftsDistributionStatement
import Definitions.hex_43.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumGl2FirstColumnUnitSetSuccFibreStatement
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory.KummerEisensteinGalois
namespace GlobalTheory.KummerEisensteinGalois.LevelT
end GlobalTheory.KummerEisensteinGalois.LevelT


