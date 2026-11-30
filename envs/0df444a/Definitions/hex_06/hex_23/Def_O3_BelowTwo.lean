-- Prove2me | Definitions.hex_06.hex_23.Def_O3_BelowTwo
-- name    : O3_BelowTwo
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:09:50.53427+00:00
-- url     : https://prove2.me/theorems/06234b3a-9875-52d8-a121-57e39dadb5d6
-- title:
--   Below Two
-- statement:
--   Definitions and structural lemmas for Below Two, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
set_option autoImplicit true
namespace O3
def BelowTwoRegime (p : ℝ) : Prop := 1 < p ∧ p < 2
def belowSigma (p : ℝ) : ℝ := p - 1
noncomputable def belowLambda (eps D : ℝ) : ℝ := eps / (4 * D)
noncomputable def belowRho (sigma eps : ℝ) : ℝ := sigma * eps / 32
noncomputable def belowQ (kappa sigma : ℝ) : ℝ :=
  4096 * kappa ^ 2 / sigma ^ 4
noncomputable def belowTau (M lambda sigma : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 + 4 * M / (lambda * sigma)))
noncomputable def belowWeight (M tau : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if n = 0 then 1 / M else belowWeight M tau n / (1 - tau)
structure BelowPhaseState (d : ℕ) where
  iteration : ℕ
  accelerated : Vec d
  estimateMinimizer : Vec d
  weight : ℝ
  queries : List (Observation d)
def BelowPhaseState.callCount (state : BelowPhaseState d) : ℕ :=
  state.queries.length
def BelowPhaseState.recordIteration
    (state : BelowPhaseState d) (accelerated estimateMinimizer : Vec d)
    (weight : ℝ) (atY atAccelerated : Observation d) : BelowPhaseState d :=
  { iteration := state.iteration + 1
    accelerated := accelerated
    estimateMinimizer := estimateMinimizer
    weight := weight
    queries := state.queries ++ [atY, atAccelerated] }
def belowPhaseTrace {d N : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin N → Vec d) : List (Observation d) :=
  (List.finRange N).flatMap fun i =>
    [oracle.observe (y i), oracle.observe (accelerated i)]
def ObservationTraceExact {d : ℕ} (oracle : PairOracle d)
    (trace : List (Observation d)) : Prop :=
  ∀ observation ∈ trace, observation = oracle.observe observation.point
def belowTrialTrace {d N : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin N → Vec d) (extraction : Vec d) :
    List (Observation d) :=
  belowPhaseTrace oracle y accelerated ++ [oracle.observe extraction]
end O3


