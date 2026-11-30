-- Prove2me | solution 1 for VariableBound.ArithNat.g_le_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T02:33:09.893352+00:00
-- url     : https://prove2.me/submissions/b7973bd8-a8d2-4dc6-9e72-0953b2997005

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_50.hex_a3.Def_VariableBound_Top_ArithDefs
import Definitions.hex_03.hex_0b.Def_UniformInK_Top_ArithNat
import Definitions.hex_30.hex_3b.Def_ClauseBound_ParityChecks_ArithAux
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_de.hex_74.Def_ClauseBound_TopN_Budget
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_63.hex_44.Def_VariableBound_Top_ArithNat
import Theorems.hex_13.hex_01.Thm_ClauseBound_ParityChecks_Params_Big_pow_le_n
import Theorems.hex_ed.hex_8d.Thm_ClauseBound_TopN_Arith_pow_le_n
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open VariableBound VariableBound.ArithNat
open Groundwork PaddedDescent PaddedDescent.F CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.Arith ClauseBound.ParityChecks UniformInK UniformInK.ArithNat VariableBound.Net
variable {β k K n C₀ : ℕ}
namespace VariableBound.ArithNat
theorem _root_.solution (hK : 2 ≤ K) (hn17 : K ^ 17 ≤ n) : 3 * K ^ 8 ≤ n := by
  have h4 : 3 ≤ K ^ 2 := by nlinarith
  calc 3 * K ^ 8 ≤ K ^ 2 * K ^ 8 := Nat.mul_le_mul_right _ h4
    _ = K ^ 10 := by ring
    _ ≤ n := pow_le_n (by omega) hn17 (by norm_num)
end VariableBound.ArithNat
