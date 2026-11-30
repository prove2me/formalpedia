-- Prove2me | Definitions.hex_65.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_GelFlag
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_GelFlag
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:40:30.07959+00:00
-- url     : https://prove2.me/theorems/65b12f7d-ee41-58fa-a348-cc1a0323c4a6
-- title:
--   Gel Flag
-- statement:
--   Definitions and structural lemmas for Gel Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GelfandFlags/GelFlag.lean

import Definitions.hex_b7.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_GelFlagB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open scoped ContDiff
namespace PositivityTheory.RgBcC.VC.GFC
open PositivityTheory.RgBcC PositivityTheory.RgBcC.VC.GFB
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
section Blocks
variable (blk : Fin n → ℕ)
def IsUp (N : Mat n) : Prop := ∀ a b, ¬ blk a < blk b → N a b = 0
def IsDiag (y : Mat n) : Prop := ∀ a b, blk a ≠ blk b → y a b = 0
def S0 (c : Fin n → ℂ) : Prop := ∀ j, blk j ≠ 0 → c j = 0
def S1 (c : Fin n → ℂ) : Prop := ∀ j, blk j = 2 → c j = 0
variable {blk}
end Blocks
end PositivityTheory.RgBcC.VC.GFC


