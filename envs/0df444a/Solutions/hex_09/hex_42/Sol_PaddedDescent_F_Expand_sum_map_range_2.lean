-- Prove2me | solution 2 for PaddedDescent.F.Expand.sum_map_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:24.116484+00:00
-- url     : https://prove2.me/submissions/ffe24880-97d2-43b2-bb80-4955b34b80b5

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_da.hex_75.Def_PaddedDescent_F_SideF
import Definitions.hex_dd.hex_0a.Def_PaddedDescent_F_Expand
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
import Theorems.hex_28.hex_75.Thm_Groundwork_Stepped_sum_map_range
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum


set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Expand
open Groundwork Groundwork.Prog Groundwork.Grid Finset
theorem solution (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map f).sum = ∑ y ∈ range n, f y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
