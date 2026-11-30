-- Prove2me | solution 1 for GeneralPieces.opFacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:43:52.894198+00:00
-- url     : https://prove2.me/submissions/834be788-8302-4169-87b3-18a78e859727

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ac.hex_90.Def_GeneralPieces_Ring_Basic
import Definitions.hex_ee.hex_0b.Def_GeneralPieces_Ring_OpFacts
import Theorems.hex_c1.hex_fb.Thm_GeneralPieces_Ring_Bd_mono
import Theorems.hex_b7.hex_58.Thm_GeneralPieces_Ring_finite_terms
import Theorems.hex_26.hex_72.Thm_GeneralPieces_Ring_opMon_perm
import Theorems.hex_54.hex_92.Thm_GeneralPieces_Ring_op_tpow
import Theorems.hex_55.hex_d2.Thm_GeneralPieces_Ring_op_add_right
import Theorems.hex_85.hex_04.Thm_GeneralPieces_Ring_op_smul_right
import Theorems.hex_2e.hex_98.Thm_GeneralPieces_Ring_op_add_left
import Theorems.hex_58.hex_fd.Thm_GeneralPieces_Ring_op_smul_left

set_option autoImplicit false
section
section
open GeneralPieces
open AppHalfPieces GeneralPieces.Ring
namespace GeneralPieces
theorem _root_.solution : OpFacts where
  finite := finite_terms
  perm := fun _ _ r f h => opMon_perm h r f
  mono := op_tpow
  add_right := op_add_right
  smul_right := op_smul_right
  add_left := op_add_left
  smul_left := op_smul_left
end GeneralPieces
