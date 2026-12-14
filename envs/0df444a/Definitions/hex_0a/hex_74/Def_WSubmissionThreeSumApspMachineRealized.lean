-- Prove2me | Definitions.hex_0a.hex_74.Def_WSubmissionThreeSumApspMachineRealized
-- name    : WSubmissionThreeSumApspMachineRealized
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:35:50.55307+00:00
-- url     : https://prove2.me/theorems/0a743894-c55f-5382-9f4a-11f0642e826c
-- title:
--   W module Submission.ThreeSumApsp.Machine.Realized
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_f9.hex_06.Def_WSubmissionThreeSumApspMachineSolving
import Definitions.hex_11.hex_a5.Def_WSubmissionEndStatement
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# A running time that is realized on the word RAM

The deductions between running-time claims are made for an arbitrary reading `M : DetTimeModel` of
"is solved by a deterministic algorithm in time T".  `RealizedWithin` is the link to programs: the
problem is solved on the word RAM, in its input layout, within `c T + c` steps.
-/


open EndStatement (Instr)

namespace ThreeSumApsp.WordRam

/-- For every exponent `κ` some program solves the problem `prob` on all instances in `dom` of size
`n ≥ 1` whose numbers are bounded by `U = n^κ`, within `c T + c` steps for some constant `c ≥ 0`.

On the machine every number occupies one cell, and the slope of the word size is chosen after the
exponent `κ`.  The running-time claims allow for numbers that take several words; their bounds are
correspondingly larger, and hold all the more when a number fits into one word. -/
def RealizedWithin (prob : Problem) (size bound : prob.Inst → ℕ) (dom : prob.Inst → Prop)
    (T : prob.Inst → ℝ) : Prop :=
  ∀ κ : ℕ, ∃ (P : List Instr) (b : ℕ) (c : ℝ), 0 ≤ c ∧
    Solves prob P b (fun x => dom x ∧ 1 ≤ size x ∧ bound x = size x ^ κ) (fun x => c * T x + c)

/-- `RealizedWithin` for a problem of the form of `EndStatement.lean`, on the instances of all
sizes, 0 included: for every exponent `κ` some program solves all instances whose numbers are
bounded by `U = n^κ`, within `c max(T, 0) + c` steps. (A running time `T n U` says nothing at
`n = 0`.) -/
def Realized (Q : EndStatement.Problem) (T : ℕ → ℝ → ℝ) : Prop :=
  ∀ κ : ℕ, ∃ (P : List Instr) (b : ℕ) (c : ℝ), 0 ≤ c ∧
    Solves (ofEnd Q) P b (fun x => x.U = x.n ^ κ) (fun x => c * max (T x.n x.U) 0 + c)

end ThreeSumApsp.WordRam


