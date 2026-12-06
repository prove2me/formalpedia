-- Prove2me | solution 1 for ssc_tm_signed_word_add
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:43.303984+00:00
-- url     : https://prove2.me/submissions/6085b244-4d1e-4c8d-8e33-5702728fed27

import Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery
import Theorems.hex_ae.hex_47.Thm_ssc_tm_binary_add
open Ssc Ssc.D1 Ssc.D1.RationalJet

private theorem decodeBits (w z : ℕ) (small : z<2^w) :
    Ssc.bitsValue ((List.finRange w).map (fun i=>z.testBit i.val))=z := by
  induction w generalizing z with
  | zero =>
    have : z=0 := by simpa using small
    simp [this,Ssc.bitsValue]
  | succ w ih =>
    have half : z/2<2^w := by rw [pow_succ] at small; omega
    rw [List.finRange_succ,List.map_cons,List.map_map]
    change (if z.testBit 0 then 1 else 0)+2*Ssc.bitsValue ((List.finRange w).map (fun i=>z.testBit (i.val+1)))=z
    simp only [Nat.testBit_succ,ih _ half,Nat.testBit_zero,decide_eq_true_eq]
    split <;> omega

theorem solution (w : ℕ) (x y : ℤ) (L R : List Symbol) (atPos : ℤ) :
    let pairs := residuePairs w x y
    let result := addPairs pairs false
    let top := atPos+2*(w:ℤ)
    let last := arithmeticCfg (addRead result.2) ((pairWord result.1).reverse++L) (.sep::R) top
    Segment addMachine atPos top (arithmeticCfg (addRead false) L (pairWord pairs++.sep::R) atPos)
      (3*w) last ∧ Turing.TM0.step addMachine last.1=none ∧
      (bitsValue (result.1.map Prod.snd):ZMod (2^w))=((x+y:ℤ):ZMod (2^w)) := by
  let pairs := residuePairs w x y
  let result := addPairs pairs false
  have size : pairs.length=w := by simp [pairs,residuePairs]
  have lhs : bitsValue (pairs.map Prod.fst)=(x:ZMod (2^w)).val := by
    simpa [pairs,residuePairs,Function.comp_def] using decodeBits w (x:ZMod (2^w)).val (ZMod.val_lt _)
  have rhs : bitsValue (pairs.map Prod.snd)=(y:ZMod (2^w)).val := by
    simpa [pairs,residuePairs,Function.comp_def] using decodeBits w (y:ZMod (2^w)).val (ZMod.val_lt _)
  obtain ⟨run,halt,_,sum⟩ := ssc_tm_binary_add pairs false L R atPos
  rw [size] at run halt sum
  refine ⟨run,halt,?_⟩
  change bitsValue (result.1.map Prod.snd)+(if result.2 then 2^w else 0)=
    bitsValue (pairs.map Prod.fst)+bitsValue (pairs.map Prod.snd)+0 at sum
  rw [lhs,rhs,Nat.add_zero] at sum
  have modsum := congrArg (fun v:ℕ => (v : ZMod (2^w))) sum
  cases flag : result.2 <;>
    simp [flag,Nat.cast_add] at modsum <;> simpa [result] using modsum
