-- Prove2me | solution 2 for ClauseBound.TopN.EvalW.prod_map_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:30.456912+00:00
-- url     : https://prove2.me/submissions/e3bce19f-0b66-408e-afac-186730f9965f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_70.hex_6d.Def_ClauseBound_TopN_Defs
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Definitions.hex_87.hex_e3.Def_PaddedDescent_F_MarkPi
import Definitions.hex_87.hex_e3.Def_PaddedDescent_F_MarkPi
import Definitions.hex_29.hex_8a.Def_ClauseBound_TopN_EvalW
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.TopN ClauseBound.TopN.EvalW
open Groundwork Groundwork.Prog Finset PaddedDescent.F PaddedDescent.F.Mark
theorem solution (f : ℕ → ℤ) (k : ℕ) : ((List.range k).map f).prod = ∏ a ∈ range k, f a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
