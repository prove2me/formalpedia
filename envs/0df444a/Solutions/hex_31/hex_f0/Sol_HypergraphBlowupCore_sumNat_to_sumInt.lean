-- Prove2me | solution 1 for HypergraphBlowupCore.sumNat_to_sumInt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:14:58.392541+00:00
-- url     : https://prove2.me/submissions/bf9167cd-3706-4096-993c-52de48a319d0

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem solution (n : Nat) (f : Fin n → Nat) :
    (sumNat n f : Int) = sumInt n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, sumInt, Int.natCast_add, ih]
