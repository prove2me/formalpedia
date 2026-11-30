-- Prove2me | solution 1 for Complement.stCounts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:43:47.726222+00:00
-- url     : https://prove2.me/submissions/f849e7da-1ba3-4180-b188-8deef55fd0a2

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_06.hex_69.Def_Complement_Defs
import Definitions.hex_51.hex_bd.Def_Complement_Sets
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_bf.hex_07.Def_GraphProblems_Cert
import Mathlib.Tactic
import Definitions.hex_2e.hex_db.Def_Complement_Readers
import Theorems.hex_63.hex_01.Thm_Complement_stIndepAlone
import Theorems.hex_95.hex_73.Thm_Complement_stReaders
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_f6.hex_58.Thm_Groundwork_Stepped_mapIn_runs
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono


set_option autoImplicit false
section
section
open Complement
open Groundwork Groundwork.Prog CountKSat GraphProblems
namespace Complement
theorem _root_.solution : StCounts := fun Z δ c hZ n G s hs => by
  obtain ⟨⟨r1, c1⟩, r2, c2⟩ := stReaders n G s hs
  constructor
  · obtain ⟨hsh, hl⟩ := stIndepAlone.2 n (matrix Gᶜ)
    obtain ⟨T, hr, hT⟩ := hZ n s _ hs hsh
    rw [← r1, c1] at hr
    exact ⟨T, (Stepped.mapIn_runs hr).mono le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) c)), hT⟩
  · obtain ⟨hsh, hl⟩ := stIndepAlone.2 n (matrix G)
    obtain ⟨T, hr, hT⟩ := hZ n (n - s) _ (Nat.sub_le n s) hsh
    rw [← r2, c2] at hr
    exact ⟨T, (Stepped.mapIn_runs hr).mono le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) c)), hT⟩
end Complement
