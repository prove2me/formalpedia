-- Prove2me | solution 1 for Groundwork.Decode.length_enc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T15:42:12.648759+00:00
-- url     : https://prove2.me/submissions/60970121-433d-4ddf-9f69-43cddacc5b8f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ea.hex_61.Def_ThreeSatStatement
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
import Mathlib.Data.Nat.Size
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Theorems.hex_74.hex_b0.Thm_Groundwork_Decode_enc_eq
import Theorems.hex_e0.hex_44.Thm_Groundwork_Decode_length_body
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words



set_option autoImplicit false
section
open Groundwork Groundwork.Decode
open Sat3
namespace Groundwork.Decode
theorem _root_.solution {n : ℕ} (φ : CNF n) : (enc φ).length = n + 1 + φ.length * (3 * (Nat.log2 (2 * n) + 1)) := by
  simp only [enc_eq, List.length_append, List.length_replicate, List.length_cons, length_body]; omega
end Groundwork.Decode
