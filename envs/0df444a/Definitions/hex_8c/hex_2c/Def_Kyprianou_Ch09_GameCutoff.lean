-- Prove2me | Definitions.hex_8c.hex_2c.Def_Kyprianou_Ch09_GameCutoff
-- name    : Kyprianou_Ch09_GameCutoff
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T18:36:01.497606+00:00
-- url     : https://prove2.me/theorems/8c2ce3b1-7777-5f61-90f8-882181bc1957
-- title:
--   Finite cutoff and lower-player tie conventions for a Dynkin game
-- statement:
--   The finite horizon truncates the first of two stopping times; payoff precedence goes to the maximizing lower-reward player on ties, and a separately specified payoff is used when both stops are infinite.
-- source:
--   Kyprianou (2006), Chapter 9, Lemma 9.13.

import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open scoped NNReal

namespace Kyprianou.Ch09.Games

/-- Truncate the first of two possibly infinite stops at a finite horizon. -/
noncomputable def gameCap (τ σ : WithTop ℝ≥0) (n : ℝ≥0) : ℝ≥0 :=
  WithTop.recTopCoe (C := fun _ => ℝ≥0) n (fun t => min t n) (min τ σ)

/-- Put the maximizing stop first in ties, including at the finite cutoff.
Before either stop the caller supplies its own cutoff payoff. -/
noncomputable def cappedGamePayoff (low high cut : ℝ≥0 → ℝ)
    (τ σ : WithTop ℝ≥0) (n : ℕ) : ℝ :=
  if τ ≤ σ ∧ τ ≤ ↑(n : ℝ≥0) then low (τ.untopD 0)
  else if σ < τ ∧ σ ≤ ↑(n : ℝ≥0) then high (σ.untopD 0)
  else cut n

/-- The game pays the lower terminal amount when both stops are infinite. -/
noncomputable def pathGamePayoff (low high : ℝ≥0 → ℝ) (terminal : ℝ)
    (τ σ : WithTop ℝ≥0) : ℝ :=
  if τ = ⊤ ∧ σ = ⊤ then terminal
  else if τ ≤ σ then low (τ.untopD 0)
  else high (σ.untopD 0)

end Kyprianou.Ch09.Games


