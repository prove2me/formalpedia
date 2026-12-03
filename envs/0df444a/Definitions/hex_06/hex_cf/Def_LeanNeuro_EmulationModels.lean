-- Prove2me | Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels
-- name    : LeanNeuro_EmulationModels
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:39:25.038374+00:00
-- url     : https://prove2.me/theorems/06cf2fda-cde9-5002-a3c4-9b4644b1a466
-- title:
--   LeanNeuro models for observation, emulation, and discrete membrane dynamics
-- statement:
--   Reusable definitions for deterministic finite-input experiments, exact and metric approximate emulation, and a discrete leaky integrate-and-fire model. The sources are the corresponding modules of LeanNeuro at commit aad22db00bf62187b5485c3b6ce523c950db1301 (Apache-2.0; Copyright (c) 2026 Yasufumi Nakata). The formal objects model selected observables, not biological fidelity.
-- source:
--   https://github.com/yasufumi-nakata/LeanNeuro/blob/aad22db00bf62187b5485c3b6ce523c950db1301/LeanNeuro

/-
Copyright (c) 2026 Yasufumi Nakata.
SPDX-License-Identifier: Apache-2.0
Extracted from LeanNeuro at aad22db00bf62187b5485c3b6ce523c950db1301.
Apache-2.0 license: https://github.com/yasufumi-nakata/LeanNeuro/blob/aad22db00bf62187b5485c3b6ce523c950db1301/LICENSE
-/
import Mathlib

namespace LeanNeuro.Dynamics

universe u v w

/-- A deterministic discrete-time model with a chosen observation function. -/
structure DiscreteSystem (State : Type u) (Input : Type v) (Output : Type w) where
  step : State → Input → State
  observe : State → Output

namespace DiscreteSystem

variable {State : Type u} {Input : Type v} {Output : Type w}

/-- Apply inputs in list order, returning the state after the final input. -/
def run (system : DiscreteSystem State Input Output) (initial : State) :
    List Input → State
  | [] => initial
  | input :: inputs => run system (system.step initial input) inputs

/-- Observe the initial state and every subsequent state, including the last. -/
def trace (system : DiscreteSystem State Input Output) (initial : State) :
    List Input → List Output
  | [] => [system.observe initial]
  | input :: inputs => system.observe initial :: trace system (system.step initial input) inputs

/-- Two states give the same chosen observations for every finite common input list. -/
def Indistinguishable (system : DiscreteSystem State Input Output) (left right : State) : Prop :=
  ∀ inputs, system.trace left inputs = system.trace right inputs
end DiscreteSystem
end LeanNeuro.Dynamics

namespace LeanNeuro.Observation

universe u v w

variable {State : Type u} {Observation : Type v}

/-- A decoder that exactly recovers every state from the specified observation. -/
def ExactDecoder (observe : State → Observation) (decode : Observation → State) : Prop :=
  ∀ state, decode (observe state) = state
end LeanNeuro.Observation

namespace LeanNeuro.Emulation

open Dynamics

universe u₁ u₂ u₃ v w

/-- A state map preserving both one-step dynamics and the chosen observation. -/
structure ExactEmulation
    {SourceState : Type u₁} {TargetState : Type u₂} {Input : Type v} {Output : Type w}
    (source : DiscreteSystem SourceState Input Output)
    (target : DiscreteSystem TargetState Input Output) where
  encode : SourceState → TargetState
  step_commutes : ∀ state input,
    encode (source.step state input) = target.step (encode state) input
  observe_commutes : ∀ state, target.observe (encode state) = source.observe state
end LeanNeuro.Emulation

namespace LeanNeuro.Emulation

open Dynamics

/-- Accumulated state error under a fixed nonnegative amplification and local error budget. -/
def errorBudget (amplification perStepError : ℝ) : ℕ → ℝ → ℝ
  | 0, initialError => initialError
  | n + 1, initialError => amplification * errorBudget amplification perStepError n initialError +
      perStepError

universe u₁ u₂ v w

/--
A model encoding with a uniform one-step state error bound. This definition does
not assert that arbitrary neuroscience models satisfy such a bound.
-/
structure ApproximateEmulation
    {SourceState : Type u₁} {TargetState : Type u₂} {Input : Type v} {Output : Type w}
    [MetricSpace TargetState]
    (source : DiscreteSystem SourceState Input Output)
    (target : DiscreteSystem TargetState Input Output) where
  encode : SourceState → TargetState
  amplification : ℝ
  perStepError : ℝ
  amplification_nonneg : 0 ≤ amplification
  perStepError_nonneg : 0 ≤ perStepError
  step_error : ∀ sourceState targetState input,
    dist (target.step targetState input) (encode (source.step sourceState input)) ≤
      amplification * dist targetState (encode sourceState) + perStepError
end LeanNeuro.Emulation

namespace LeanNeuro.Neurons

/-- Parameters of a convex, discrete leaky update. The same definition works
over the rationals (executable examples) and the reals (mathematical models). -/
structure LeakyParams (α : Type*) [CommRing α] [LinearOrder α] where
  decay : α
  decay_nonneg : 0 ≤ decay
  decay_le_one : decay ≤ 1

namespace Leaky

variable {α : Type*} [CommRing α] [LinearOrder α]

/-- One update, with the input applied before the new voltage is returned. -/
def step (p : LeakyParams α) (voltage drive : α) : α :=
  p.decay * voltage + (1 - p.decay) * drive

/-- Process a finite input list in chronological order. -/
def run (p : LeakyParams α) : α → List α → α
  | voltage, [] => voltage
  | voltage, drive :: inputs => run p (step p voltage drive) inputs
end Leaky
end LeanNeuro.Neurons

namespace LeanNeuro.Neurons

/-- Parameters for a discrete LIF neuron, with reset strictly below threshold. -/
structure LIFParams (α : Type*) [CommRing α] [LinearOrder α] where
  membrane : LeakyParams α
  threshold : α
  reset : α
  reset_lt_threshold : reset < threshold

namespace LIF

variable {α : Type*} [CommRing α] [LinearOrder α]

/-- The event generated by this input, tested before reset. -/
def fires (p : LIFParams α) (voltage drive : α) : Bool :=
  decide (p.threshold ≤ Leaky.step p.membrane voltage drive)

/-- The state after one input, threshold test, and possible reset. -/
def step (p : LIFParams α) (voltage drive : α) : α :=
  if p.threshold ≤ Leaky.step p.membrane voltage drive then p.reset
  else Leaky.step p.membrane voltage drive

/-- Process a finite input list in chronological order. -/
def run (p : LIFParams α) : α → List α → α
  | voltage, [] => voltage
  | voltage, drive :: inputs => run p (step p voltage drive) inputs
end LIF
end LeanNeuro.Neurons

namespace LeanNeuroTests.Neurons

open LeanNeuro.Neurons

def halfLeak : LeakyParams ℚ where
  decay := 1 / 2
  decay_nonneg := by norm_num
  decay_le_one := by norm_num

def exampleLIF : LIFParams ℚ where
  membrane := halfLeak
  threshold := 3 / 4
  reset := 0
  reset_lt_threshold := by norm_num
end LeanNeuroTests.Neurons


