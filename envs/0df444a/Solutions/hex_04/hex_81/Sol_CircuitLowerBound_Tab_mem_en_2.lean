-- Prove2me | solution 2 for CircuitLowerBound.Tab.mem_en
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:15:20.181624+00:00
-- url     : https://prove2.me/submissions/11a42d75-261d-40a3-91a2-664fcd0c62fb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_2f.Def_CircuitLowerBound_Tab_Frame
import Mathlib.Tactic
import Definitions.hex_fd.hex_7a.Def_CircuitLowerBound_Tab_Table
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words



set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Tab
open ENP Turing
variable (N : TM2ComputableAux Bool Bool)
variable {N}
namespace CircuitLowerBound.Tab
theorem _root_.solution {ι : Type} [Finite ι] (i : ι) : i ∈ en ι := by simp [en]
end CircuitLowerBound.Tab
