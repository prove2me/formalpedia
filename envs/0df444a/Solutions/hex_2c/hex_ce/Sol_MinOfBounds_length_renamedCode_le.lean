-- Prove2me | solution 1 for MinOfBounds.length_renamedCode_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:08:40.497018+00:00
-- url     : https://prove2.me/submissions/3266fc64-7288-43bc-9e40-e653e5a59d1a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d9.hex_56.Def_MinOfBounds_Defs
import Definitions.hex_a0.hex_ad.Def_VariableBound_Paper_Rename_Math
import Definitions.hex_74.hex_2c.Def_VariableBound_Paper_Rename_Compact
import Definitions.hex_9a.hex_52.Def_VariableBound_Paper_Rename_Code
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Dedup
import Definitions.hex_8e.hex_c9.Def_MinOfBounds_Rename
import Theorems.hex_34.hex_1c.Thm_MinOfBounds_renamedCode_eq
import Theorems.hex_9b.hex_6d.Thm_MinOfBounds_numOcc_le_mul
import Theorems.hex_0a.hex_98.Thm_Groundwork_DecodeK_length_enc
import Theorems.hex_03.hex_0e.Thm_Groundwork_Decode_length_enc
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_e1.hex_a9.Thm_VariableBound_Rename_lengthEncC
import Theorems.hex_1a.hex_cb.Thm_VariableBound_Rename_length_ren
import Theorems.hex_81.hex_b6.Thm_VariableBound_Rename_numOcc_le
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open MinOfBounds
open Groundwork Groundwork.Decode VariableBound.Rename MainTheoremForms
open Sat3 (CNF)
namespace MinOfBounds
theorem _root_.solution {k V : ℕ} (φ : CNF V) (h : ∀ C ∈ φ, C.length ≤ k) : (renamedCode k φ).length ≤ 2 * (encC k φ).length := by
  have h1 := numOcc_le_mul φ h
  have h2 : Nat.log2 (2 * numOcc φ) ≤ Nat.log2 (2 * V) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.mul_le_mul_left _ (numOcc_le φ))
  have h3 : φ.length * (k * (Nat.log2 (2 * numOcc φ) + 1)) ≤ φ.length * (k * (Nat.log2 (2 * V) + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ h2))
  have h4 : φ.length * k ≤ φ.length * (k * (Nat.log2 (2 * V) + 1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [renamedCode_eq, lengthEncC, SatM.enc, List.length_append, List.length_replicate, List.length_cons, DecodeK.length_enc, length_ren]
  omega
end MinOfBounds
