-- Prove2me | solution 2 for CircuitLowerBound.SmallFacts.pack_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:05:46.203519+00:00
-- url     : https://prove2.me/submissions/2039c774-07e9-43e2-9543-aab05595ed4c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_96.hex_55.Def_CircuitLowerBound_Interfaces
import Mathlib.Tactic
import Definitions.hex_8e.hex_21.Def_CircuitLowerBound_Small

set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.SmallFacts
namespace CircuitLowerBound.SmallFacts
theorem _root_.solution {x y A M : ℕ} (hx : x < A) (hy : y < M) : x * M + y < A * M :=
  calc x * M + y < x * M + M := by omega
    _ = (x + 1) * M := by ring
    _ ≤ A * M := Nat.mul_le_mul_right _ hx
end CircuitLowerBound.SmallFacts
