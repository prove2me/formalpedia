-- Prove2me | solution 1 for LeanNeuro.Observation.no_history_decoder_of_indistinguishable
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:50:32.55115+00:00
-- url     : https://prove2.me/submissions/54fe62fe-9547-49b2-92f5-b1ec85bb8553

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

open LeanNeuro.Observation
universe u v w

theorem solution {State : Type u}
    {Input : Type v} {Output : Type w}
    (system : LeanNeuro.Dynamics.DiscreteSystem State Input Output)
    (left right : State) (different : left ≠ right)
    (same : system.Indistinguishable left right) (inputs : List Input) :
    ¬ ∃ decode : List Output → State,
      ExactDecoder (fun state => system.trace state inputs) decode := by
  rintro ⟨decode, recovers⟩
  apply different
  calc
    left = decode (system.trace left inputs) := (recovers left).symm
    _ = decode (system.trace right inputs) := congrArg decode (same inputs)
    _ = right := recovers right

#print axioms solution
