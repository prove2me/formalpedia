-- Prove2me | Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolic
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:48:51.427286+00:00
-- url     : https://prove2.me/theorems/ccb5ff03-efa0-4e5b-a04d-55136686881a
-- title:
--   Exists Root Involution Parabolic
-- statement:
--   Definitions and structural lemmas for Exists Root Involution Parabolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRootInvolutionParabolic.lean

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
namespace GlobalTheory.ChamberFlip
open Finset GlobalTheory.Chamber
variable {k : ℕ}
def lowTop (S : Finset (SV k)) : SV k :=
  if h : ∃ a ∈ insert 0 S, ∀ b ∈ insert 0 S, Below b a then h.choose else 0
def upBot (S : Finset (SV k)) : SV k :=
  if h : ∃ a ∈ S, ∀ b ∈ S, Below a b then h.choose else 0
def lowSet (W : Finset (SV k)) (v : SV k) : Finset (SV k) := W.filter (Below · v)
def highSet (W : Finset (SV k)) (v : SV k) : Finset (SV k) := W.filter (Below v ·)
def wallFlip (W : Finset (SV k)) (v : SV k) : SV k :=
  if (highSet W v).Nonempty then fun i => if v i = 0 then upBot (highSet W v) i else lowTop (lowSet W v) i
  else fun i => if lowTop (lowSet W v) i = 0 then -v i else lowTop (lowSet W v) i
end GlobalTheory.ChamberFlip


