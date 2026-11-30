-- Prove2me | Definitions.hex_36.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceTUnitSetEqFourPieceTRaw
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceTUnitSetEqFourPieceTRaw
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:00:08.411889+00:00
-- url     : https://prove2.me/theorems/36e821da-e938-4d9f-8924-de6db6716d82
-- title:
--   Piece TUnit Set Eq Four Piece TRaw
-- statement:
--   Definitions and structural lemmas for Piece TUnit Set Eq Four Piece TRaw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceTUnitSetEqFourPieceTRaw.lean

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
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
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.Smoothing
namespace GlobalTheory.TameSmoothing
variable {K : Type*} [Field K] [CharZero K]
end GlobalTheory.TameSmoothing


