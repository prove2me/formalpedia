-- Prove2me | solution 1 for CountKSat.cntN_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:27:49.044311+00:00
-- url     : https://prove2.me/submissions/ea51ca36-5839-4974-85c9-b8066a681f1d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Mathlib.Tactic.Tauto
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Theorems.hex_2b.hex_0b.Thm_CountKSat_StepCount_holds_append
import Theorems.hex_1b.hex_ff.Thm_CountKSat_StepCount_holds_addP
import Theorems.hex_7c.hex_1e.Thm_CountKSat_StepCount_holds_singleton
import Theorems.hex_1a.hex_bb.Thm_CountKSat_StepCount_holds_negU
import Theorems.hex_c8.hex_c6.Thm_CountKSat_StepCount_holds_petals
import Theorems.hex_ed.hex_95.Thm_CountKSat_StepCount_card_split
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
open CountKSat
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog
open StepCount
namespace CountKSat
theorem _root_.solution (n : ℕ) (X s : PFml) (H : PCl) (P : PFml) (hP : ∀ Q ∈ P, ∃ C ∈ s, ∀ l ∈ C, l ∈ H ∨ l ∈ Q) :
    cntN n (X ++ s) = cntN n (X ++ addP [H] s) + cntN n ((negU H ++ X) ++ addP P s) := by
  refine card_split _ (fun a : Fin n → Bool => ∃ l ∈ H, ext a l.1 = l.2) _ _ (fun a => ?_) (fun a => ?_)
  · change Holds _ _ ↔ Holds _ _ ∧ _
    rw [holds_append, holds_append, holds_addP, holds_singleton]
    tauto
  · change Holds _ _ ↔ Holds _ _ ∧ _
    rw [holds_append, holds_append, holds_append, holds_addP, holds_negU]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h4⟩; exact ⟨⟨h2, h4⟩, h1⟩
    · rintro ⟨⟨h2, h4⟩, h1⟩; exact ⟨⟨h1, h2⟩, holds_petals hP h1 h4, h4⟩
end CountKSat
