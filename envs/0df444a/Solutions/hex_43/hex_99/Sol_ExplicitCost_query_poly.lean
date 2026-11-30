-- Prove2me | solution 1 for ExplicitCost.query_poly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:42:17.961939+00:00
-- url     : https://prove2.me/submissions/590d6424-e77d-4166-8b45-b6eff8302510

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_49.hex_75.Def_CountedRecursion_Answers
import Mathlib.Tactic
import Definitions.hex_b2.hex_72.Def_CountedRecursion_PolyRules

set_option autoImplicit false
section
section
open ExplicitCost
open Groundwork QueryMachines QueryMachines.QueryMachine Printed
variable {Q Q' A A' C α α₁ α₂ β γ : Type} [Enc Q] [Enc Q'] [Enc A] [Enc A'] [Enc α] [Enc α₁] [Enc α₂] [Enc β] [Enc γ]
namespace ExplicitCost
theorem _root_.solution [HasSize α] [HasSize A] [Carried α] [Carried A] {h : α → Q} (hh : PolyT h) : (QueryMachine.query h : QueryMachine Q A α A).PolyTimeSteps := ⟨IsPolyQ.query hh⟩
end ExplicitCost
