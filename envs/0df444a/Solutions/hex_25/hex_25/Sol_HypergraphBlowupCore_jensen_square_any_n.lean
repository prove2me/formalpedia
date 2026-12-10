-- Prove2me | solution 1 for HypergraphBlowupCore.jensen_square_any_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:15:38.17494+00:00
-- url     : https://prove2.me/submissions/d026002e-d71e-4823-af9f-a1a2440239bc

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM
import Theorems.hex_6f.hex_72.Thm_HypergraphBlowupCore_lagrange_and_cauchy_schwarz_any_n
import Theorems.hex_f1.hex_93.Thm_HypergraphBlowupCore_sumInt_congr
import Theorems.hex_1f.hex_34.Thm_HypergraphBlowupCore_sumInt_const

open HypergraphBlowupCore

theorem solution (n : Nat) (a : Fin n → Int) :
    let S := sumInt n a
    S * S ≤ (n : Int) * sumInt n (fun i => a i * a i) := by
  dsimp only
  have hcs := (lagrange_and_cauchy_schwarz_any_n n a (fun _ => 1)).2
  have h1 : sumInt n (fun i => a i * 1) = sumInt n a := by
    apply sumInt_congr; intro i; omega
  have h2 : sumInt n (fun _ => (1 : Int) * 1) = (n : Int) := by
    have := sumInt_const n 1
    have heq : sumInt n (fun _ => (1 : Int) * 1) = sumInt n (fun _ => (1 : Int)) := by
      apply sumInt_congr; intro _; omega
    rw [heq, this]; omega
  rw [h1, h2] at hcs
  rw [Int.mul_comm (n : Int)]
  exact hcs
