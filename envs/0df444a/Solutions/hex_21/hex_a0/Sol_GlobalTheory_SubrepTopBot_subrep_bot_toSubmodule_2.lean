-- Prove2me | solution 2 for GlobalTheory.SubrepTopBot.subrep_bot_toSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:20:15.926578+00:00
-- url     : https://prove2.me/submissions/456407fe-4fcf-4dd9-9fd7-dbf42683724d

import Mathlib
import Definitions.hex_f5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubrepTopToSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SubrepTopBot
open Representation
theorem solution {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
