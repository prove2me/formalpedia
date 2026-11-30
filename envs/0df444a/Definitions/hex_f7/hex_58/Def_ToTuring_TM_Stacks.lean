-- Prove2me | Definitions.hex_f7.hex_58.Def_ToTuring_TM_Stacks
-- name    : ToTuring_TM_Stacks
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T15:24:27.178794+00:00
-- url     : https://prove2.me/theorems/f758538a-a782-498d-8b5a-17651623257a
-- title:
--   Stacks
-- statement:
--   Definitions and structural lemmas for Stacks, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/TM/Stacks.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_85.hex_df.Def_ToTuring_TM_Frag
import Definitions.hex_4c.hex_42.Def_ToTuring_TM_Tree
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror


set_option autoImplicit false
section
section
namespace Groundwork.TM
open Turing
inductive Stk | main | a | b | cnt
  deriving DecidableEq
instance : Fintype Stk := ⟨{.main, .a, .b, .cnt}, fun x => by cases x <;> simp⟩
abbrev Fr := Frag (fun _ : Stk => Sym) (Option Sym)
def st (M A B N : List Sym) : Stk → List Sym
  | .main => M
  | .a => A
  | .b => B
  | .cnt => N
section
variable (M A B N W : List Sym)
end
end Groundwork.TM


