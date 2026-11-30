-- Prove2me | solution 1 for SizeCircuit.foldl_eq_iterate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:27:33.193669+00:00
-- url     : https://prove2.me/submissions/e77df78f-9191-4ffb-8a16-e85ec5b074f9

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_40.hex_dd.Def_SizeCircuit_CircuitDefs
import Definitions.hex_72.hex_ee.Def_SizeCircuit_Addition
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_5c.hex_1b.Def_ToTuring_Lib_Nat1b
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Mathlib.Tactic
import Definitions.hex_aa.hex_e0.Def_SizeCircuit_Cert
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open SizeCircuit
open Groundwork CircuitLowerBound CircuitLowerBound.Blocks
namespace SizeCircuit
theorem _root_.solution {γ : Type} (f : γ → γ) : ∀ (l : List Unit) (a : γ), l.foldl (fun c _ => f c) a = f^[l.length] a
  | [], _ => rfl
  | _ :: l, a => by rw [List.foldl_cons, solution f l, List.length_cons, Function.iterate_succ_apply]
end SizeCircuit
