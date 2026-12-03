-- Prove2me | solution 1 for LeanNeuro.Observation.exists_exactDecoder_pair_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:49:53.565066+00:00
-- url     : https://prove2.me/submissions/b1b8a6bc-3067-40f8-9d7b-e4087670cfbe

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

open LeanNeuro.Observation
universe u v w

theorem solution {State : Type u} {Observation : Type v}
    [Nonempty State] {Extra : Type w}
    (first : State → Observation) (second : State → Extra) :
    (∃ decode, ExactDecoder (fun s => (first s, second s)) decode) ↔
      ∀ x y, first x = first y → second x = second y → x = y := by
  constructor
  · rintro ⟨decode, recovers⟩ x y hfirst hsecond
    calc
      x = decode (first x, second x) := (recovers x).symm
      _ = decode (first y, second y) := congrArg decode (Prod.ext hfirst hsecond)
      _ = y := recovers y
  · intro separates
    have hinj : Function.Injective (fun s => (first s, second s)) := by
      intro x y hpair
      exact separates x y (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
    exact ⟨Function.invFun (fun s => (first s, second s)),
      Function.leftInverse_invFun hinj⟩

#print axioms solution
