-- Prove2me | solution 2 for ClauseBound.Inst.Half.Labs.sum_map_range_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:35.542155+00:00
-- url     : https://prove2.me/submissions/8e520fa9-8971-4d5c-826e-c2217d37221f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f0.hex_dd.Def_ClauseBound_Inst_HalfIfc
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
import Definitions.hex_43.hex_3c.Def_ClauseBound_Inst_HalfLabs
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Finset Groundwork PaddedDescent.F ClauseBound.Part Partitions
open Labs
open ClauseBound.Inst.Half.Labs
theorem solution (F : ℕ → ℤ) (n : ℕ) : ((List.range n).map F).sum = ∑ j ∈ range n, F j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
