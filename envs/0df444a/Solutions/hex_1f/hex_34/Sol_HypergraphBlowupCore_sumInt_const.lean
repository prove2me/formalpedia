-- Prove2me | solution 1 for HypergraphBlowupCore.sumInt_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:14:18.400837+00:00
-- url     : https://prove2.me/submissions/55adf7cc-fb2e-425f-b138-04d465fc1b2c

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem solution (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, ih]
    grind
