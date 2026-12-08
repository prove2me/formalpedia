-- Prove2me | solution 2 for CircuitLowerBound.Tab.bool_dec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:40.712456+00:00
-- url     : https://prove2.me/submissions/e42ed34e-011a-4198-b1fd-f6278f0c28f6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_2f.Def_CircuitLowerBound_Tab_Frame
import Mathlib.Tactic
import Definitions.hex_fd.hex_7a.Def_CircuitLowerBound_Tab_Table
set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Tab
open ENP Turing
variable (N : TM2ComputableAux Bool Bool)
variable {N}
variable (N) [Finite (Case N)] [∀ k, Finite (N.tm.Γ k)]
variable {N}
theorem solution {y : Bool} {p : Prop} [Decidable p] : y = decide p ↔ (y = true ↔ p) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold decide; try unfold true; first | tauto | simp_all | grind | aesop)
