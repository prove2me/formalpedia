-- Prove2me | solution 3 for GlobalTheory.SubrepTopBot.subrep_bot_toSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:45.654513+00:00
-- url     : https://prove2.me/submissions/8239dcab-08be-472a-8ef6-709a2dfab5db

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Subrepresentation; try unfold toSubmodule; first | rfl | ring | abel | norm_num | simp_all | grind)
