-- Prove2me | solution 1 for ssc_d1_packet_choice_counter
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:22.167569+00:00
-- url     : https://prove2.me/submissions/8527e396-baa7-4bd5-a833-900131c0a614

import Definitions.hex_c4.hex_69.Def_SscPacketWords
import Theorems.hex_af.hex_79.Thm_ssc_tm_counter_enumeration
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

theorem solution (r m : ℕ) :
    let W := Ssc.D1.choiceBits r m
    (∀ pick : Fin r→Fin (m+1),
      let bits := Ssc.D1.choiceWord pick
      Ssc.D1.choiceAt r m (Ssc.bitsValue bits)=some pick ∧
      ∃ t≤1+(3*W+4)*(finFunctionFinEquiv pick).val,
        Ssc.after Ssc.assignmentCounter (Ssc.counterInput W) t=some (Ssc.counterVisit bits)) ∧
    ∃ t≤(3*W+4)*2^W+1, Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput W) (fun out=>out=[]) t (W+2) := by
  let W := Ssc.D1.choiceBits r m
  have fits : (m+1)^r≤2^W := by
    have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) (m+1)) r
    simpa only [W,Ssc.D1.choiceBits,←pow_mul,Nat.mul_comm] using h
  obtain ⟨runs,halts⟩ := ssc_tm_counter_enumeration W
  refine ⟨?_,halts⟩
  intro pick
  let rank := finFunctionFinEquiv pick
  have small : rank.val<2^W := rank.isLt.trans_le fits
  have val : Ssc.bitsValue (Ssc.D1.choiceWord pick)=rank.val := decodeBits W rank.val small
  have exactness : Ssc.D1.choiceAt r m rank.val=some pick := by
    unfold Ssc.D1.choiceAt
    rw [dif_pos rank.isLt]
    exact congrArg some (finFunctionFinEquiv.symm_apply_apply pick)
  have len : (Ssc.D1.choiceWord pick).length=W := by simp [Ssc.D1.choiceWord,W]
  obtain ⟨t,lim,visit⟩ := runs _ len
  exact ⟨val ▸ exactness,t,lim.trans_eq (by rw [val]),visit⟩
