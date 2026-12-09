-- Prove2me | Definitions.hex_13.hex_da.Def_PPSLattice_ReactiveTape
-- name    : PPSLattice_ReactiveTape
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T23:52:41.486838+00:00
-- url     : https://prove2.me/theorems/13da73a9-b015-5313-9b3d-501e175c75b5
-- title:
--   Bounded reactive tape runner
-- statement:
--   A stock polynomial-time one-step kernel yields a stock polynomial-time bounded reactive runner on a single fair tape, with the exact independently sampled recursive game law.
-- source:
--   Native finite-tape execution for the reactive PPS experiment in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial
open scoped ENNReal BigOperators
namespace PPSLattice
namespace ReactiveTape

/-- A fixed step context, a unary state bound, and a unary number of fresh
coins allocated per step. -/
abbrev Config := Str × Str × Str

/-- Terminal flag, terminal response, current reactive frame. -/
abbrev Frame := Bool × Bool × Str

abbrev State := Config × Frame × Str
abbrev Step := (Str × Str × Str) → Frame

/-- Consume one disjoint block from the remaining tape. The frame cap is
only a runtime guard and can be discharged separately for a typed game. -/
def step (f : Step) (p : State × Bool) : State :=
  let s := p.1
  let block := s.2.2.take s.1.2.2.length
  let next := if s.2.1.1 then s.2.1 else f (s.1.1,s.2.1.2.2,block)
  (s.1,(next.1,next.2.1,next.2.2.take s.1.2.1.length),s.2.2.drop s.1.2.2.length)
/-- Evaluate at most one reactive step per unary fuel element and return a
fresh bit if the game reaches its fuel bound without a terminal reply. -/
def run (f : Step) (input : Str × State) : Bool :=
  let done := input.1.foldl (fun s b => step f (s,b)) input.2
  if done.2.1.1 then done.2.1.2.1 else done.2.2.headD false
/-- The experiment implemented by a runner, with independent fresh step
blocks and the original uniform-bit fuel-exhaustion convention. -/
noncomputable def law (f : Step) (cfg : Config) : ℕ → Str → PMF Bool
  | 0, _ => PMF.uniformOfFintype Bool
  | n+1, frame =>
      (AvgPHETH.uniformDist cfg.2.2.length).bind fun coins =>
        let result := f (cfg.1,frame,coins)
        if result.1 then PMF.pure result.2.1
        else law f cfg n (result.2.2.take cfg.2.1.length)

end ReactiveTape
end PPSLattice


