-- Prove2me | solution 2 for Groundwork.sum_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:55:37.954069+00:00
-- url     : https://prove2.me/submissions/c4c4e233-d817-495d-ab33-df3ce73b57bf

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_1b.hex_7a.Def_Groundwork_Net_Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Function
import Definitions.hex_ea.hex_81.Def_Groundwork_Net_Calculus
set_option autoImplicit false
section
open Groundwork
open Finset
variable {ι X' τ A α : Type*}
theorem solution [Fintype τ] [DecidableEq τ] (F : τ → ℤ) (z' : τ) :
    ∑ θ, F θ * (if z' = θ then 1 else 0) = F z' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
