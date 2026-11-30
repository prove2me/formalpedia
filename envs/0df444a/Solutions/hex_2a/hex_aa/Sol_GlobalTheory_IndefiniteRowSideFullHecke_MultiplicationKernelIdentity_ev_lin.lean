-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity.ev_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:41:24.602359+00:00
-- url     : https://prove2.me/submissions/9de0fa49-cf59-48b0-aa37-c3b999426a68

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
variable {C : Type} [Field C]
variable {O : Type} [CommRing O] {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
theorem _root_.solution (a : S → O) (s t : S) : ev a s (lin a t) = a s - a t := by
  simp [ev, lin]
end GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
