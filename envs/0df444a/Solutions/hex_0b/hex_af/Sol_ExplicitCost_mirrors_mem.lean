-- Prove2me | solution 1 for ExplicitCost.mirrors_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:27:57.920105+00:00
-- url     : https://prove2.me/submissions/95f95a5e-b913-4349-8c8d-597cbe03d68b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_af.Def_ExplicitCost_EntryDefs
import Definitions.hex_76.hex_95.Def_ExplicitCost_Mirror
import Mathlib.Tactic
import Definitions.hex_1e.hex_c7.Def_ExplicitCost_SameRuns
import Theorems.hex_c9.hex_f0.Thm_ExplicitCost_size_widenC
import Theorems.hex_1e.hex_c4.Thm_ExplicitCost_size_map_fst
import Theorems.hex_65.hex_68.Thm_ExplicitCost_Mirrors_mapOut
import Theorems.hex_f2.hex_3f.Thm_ExplicitCost_mirrors_query
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_00.hex_11.Thm_Groundwork_Sparsify_StackOK_mem
attribute [local fun_prop] Groundwork.PolyT.map



set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
variable (K g : ℕ)
namespace ExplicitCost
theorem _root_.solution : Mirrors asked.mem askedData.mem (Prod.map (widenC K g) id) (2 * K + 2 * g + 2) :=
  (mirrors_query (fun _ => rfl) (size_map_fst fun c => (size_widenC K g c).le)).mapOut _
end ExplicitCost
