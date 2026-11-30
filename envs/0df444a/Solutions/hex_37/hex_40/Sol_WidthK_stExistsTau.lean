-- Prove2me | solution 1 for WidthK.stExistsTau
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T21:43:06.748571+00:00
-- url     : https://prove2.me/submissions/bcb73c2e-fb00-4193-b7f0-846d4d868860

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Theorems.hex_7f.hex_f2.Thm_WidthK_Thresholds_exists_tau
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open WidthK
open Finset Thresholds
namespace WidthK
theorem _root_.solution : StExistsTau := fun k τ₀ _ hε => exists_tau k τ₀ hε
end WidthK
