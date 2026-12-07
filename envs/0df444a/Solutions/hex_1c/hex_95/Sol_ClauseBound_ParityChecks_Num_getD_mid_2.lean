-- Prove2me | solution 2 for ClauseBound.ParityChecks.Num.getD_mid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:06.030487+00:00
-- url     : https://prove2.me/submissions/1dd4409b-c675-4116-9099-8c185c7a943c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d3.hex_90.Def_ClauseBound_ParityChecks_RunDefs
import Definitions.hex_e2.hex_c9.Def_ClauseBound_ParityChecks_Approx
import Definitions.hex_e4.hex_9f.Def_ClauseBound_ParityChecks_Num
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks
open Finset _root_.ParityChecks
variable {X : Type} [Fintype X] (q : Par) (V : X → Finset (Fin q.m))
open ClauseBound.ParityChecks.Num
theorem solution (Ls : List Chk) (cur : Chk) : (Ls ++ [cur]).getD Ls.length [] = cur := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
