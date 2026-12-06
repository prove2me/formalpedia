-- Prove2me | solution 1 for ssc_polynomial_subset_decoder
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:46.369144+00:00
-- url     : https://prove2.me/submissions/e09ed1e2-f1ce-4a90-a3af-5367e3c53eb0

import Definitions.hex_cf.hex_01.Def_SscUnrankWord
import Theorems.hex_6c.hex_0d.Thm_ssc_ranked_subsets
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask

theorem solution :
    Nonempty (Routine UnrankWord.decoded) ∧ ∀(n k : ℕ) (S : Finset ℕ),S⊆Finset.range n → S.card=k →
      ∃x : List Bool,x.length=Nat.clog 2 (n.choose k) ∧
        UnrankWord.decoded (threeWords (natWord n) (natWord k) x)=UnrankCursor.bitmap n S := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  refine ⟨⟨UnrankWord.decoder alu⟩,?_⟩
  intro n k S sub card
  let p := Nat.clog 2 (n.choose k)
  let j := subsetRank n k S
  let x := PascalTape.digit p j
  have bound : j<n.choose k := (ssc_ranked_subsets n k S sub card).1
  have small : j<2^p := bound.trans_le (Nat.le_pow_clog (by decide : 1<2) _)
  have exact_ : bitsValue x=j := UnrankWord.value p j small
  have fit : bitsValue x<2^(n+1) := by
    rw [exact_,pow_succ]; have t := Nat.choose_le_two_pow n k; have pos := Nat.two_pow_pos n; omega
  refine ⟨x,PascalTape.digitWidth p j,?_⟩
  rw [UnrankWord.decode alu n k x fit,exact_]
  simpa only [List.append_nil] using UnrankCursor.readRank (fun a b T h c=>(ssc_ranked_subsets a b T h c).1) n k S sub card []
