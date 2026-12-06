-- Prove2me | Definitions.hex_5d.hex_a5.Def_SscShrinkWord
-- name    : SscShrinkWord
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:34.762791+00:00
-- url     : https://prove2.me/theorems/5da5e872-4eb4-54f8-a218-2372f9f74b8a
-- title:
--   Finite-word implementation of a shrinking step
-- statement:
--   Compare live degrees and update the active and fingerprint masks.

import Definitions.hex_ac.hex_1f.Def_SscDegreeScan

namespace Ssc.ShrinkWord

open D1 WordCode WordFunction WordRecords SetMask CoverMasks CoverTests TapeTask

def joinMask (n : ℕ) (x y : List Bool) := make n (fun j=>atBit x j || atBit y j)
def meetMask (n : ℕ) (x y : List Bool) := make n (fun j=>atBit x j && atBit y j)
def score (t : List Bool) (i : ℕ) := bitsValue (PackingPair.index i t)
def lower (t : List Bool) (i j : ℕ) :=
  if j< i then decide (score t j≤score t i) else !(decide (score t i≤score t j))
def selected (a t : List Bool) := make a.length (fun i=>
  atBit a i && decide (tally a.length (fun j=>atBit a j && lower t i j)=0))
def window {m : ℕ} (w : Shrink.Window m) := framed (write w.1) (write w.2)
def context (w : List Bool) := framed (start w) (joinMask (start w).length (start w) (rest w))
def advance (q : ℕ) (x w t : List Bool) :=
  let f := start w
  let a := rest w
  let win := selected a t
  if tally a.length (atBit a)≤q then w else
    framed (joinMask a.length f (meetMask a.length win x)) (minus a.length a win)

variable {b : ℕ} {x y w t : Store b→List Bool} {n q i j : Store b→ℕ}

noncomputable def joins (N : Number n) (X : Routine x) (Y : Routine y) :
    Routine (fun u=>joinMask (n u) (x u) (y u)) := by
  let k := headIndex b
  apply (tab (disj (get (lift X) k) (get (lift Y) k)) N).convert
  intro u; simp only [joinMask,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def meets (N : Number n) (X : Routine x) (Y : Routine y) :
    Routine (fun u=>meetMask (n u) (x u) (y u)) := by
  let k := headIndex b
  apply (tab (conj (get (lift X) k) (get (lift Y) k)) N).convert
  intro u; simp only [meetMask,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def cmp (alu : BinaryMagnitude.Sound) (T : Routine t) (I : Number i) (J : Number j) :
    Truth (fun u=>lower (t u) (i u) (j u)) := by
  let x := selectWord T I
  let y := selectWord T J
  apply (whenTrue (strict J I) (BinaryMagnitude.atMost alu y x) (neg (BinaryMagnitude.atMost alu x y))).convert
  intro u; simp only [lower,score,decide_eq_true_eq]
  split <;> rfl

noncomputable def winners (alu : BinaryMagnitude.Sound) (A : Routine x) (T : Routine t) :
    Routine (fun u=>selected (x u) (t u)) := by
  let i := headIndex b
  let j := headIndex (b+1)
  let smaller := conj (get (lift (lift A)) j) (cmp alu (lift (lift T)) (lift i) j)
  let good := conj (get (lift A) i) (SetMask.none smaller (lift (size A)))
  apply (tab good (size A)).convert
  intro u; simp only [selected,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def boundsWord (W : Routine w) : Routine (fun u=>context (w u)) :=
  framedWord (firstWord W) (joins (size (firstWord W)) (firstWord W) (tailWords W))

noncomputable def stepWord (alu : BinaryMagnitude.Sound) (Q : Number q) (X : Routine x) (W : Routine w) (T : Routine t) :
    Routine (fun u=>advance (q u) (x u) (w u) (t u)) := by
  let f := firstWord W
  let a := tailWords W
  let m := size a
  let win := winners alu a T
  let updated := framedWord (joins m f (meets m win X)) (minusWord m a win)
  apply (whenTrue (leTest (ones a m) Q) W updated).convert
  intro u; simp only [advance,decide_eq_true_eq]

theorem joined {m : ℕ} (X Y : Finset (Fin m)) : joinMask m (write X) (write Y)=write (X∪Y) := by
  apply same; intro j; apply Bool.eq_iff_iff.mpr; simp [written]

theorem met {m : ℕ} (X Y : Finset (Fin m)) : meetMask m (write X) (write Y)=write (X∩Y) := by
  apply same; intro j; apply Bool.eq_iff_iff.mpr; simp [written]

theorem distinctScores {m : ℕ} (G : Family m) (i : Fin m) : Shrink.degree G i<2^(m+1) := by
  have small := Finset.card_filter_le G (fun T : Finset (Fin m)=>i∈T)
  have all_ : G.card≤2^m := by simpa using Finset.card_le_univ G
  change (G.filter _).card<_ 
  rw [pow_succ]; have pos := Nat.two_pow_pos m; omega

theorem readScore {m : ℕ} (G : Family m) (i : Fin m) : score (DegreeScan.table (Shrink.degree G)) i.val=Shrink.degree G i := by
  rw [score,DegreeScan.atIndex,PascalTape.digit,BinaryMagnitude.valueEncoding,ZMod.val_natCast,
    Nat.mod_eq_of_lt (distinctScores G i)]

theorem chosen {m : ℕ} (A : Finset (Fin m)) (G : Family m) :
    selected (write A) (DegreeScan.table (Shrink.degree G))=write (Shrink.wins A (Shrink.degree G)) := by
  unfold selected; rw [show (write A).length=m by simp [write]]
  apply same
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [written,Bool.and_eq_true,decide_eq_true_eq,tallyZero,Shrink.wins,Finset.mem_filter]
  apply and_congr_right; intro _
  constructor
  · intro good j ja
    have pass := good j
    simp only [written,decide_eq_true ja,Bool.true_and,lower,readScore] at pass
    split
    · rename_i before
      rw [if_pos (show j.val< i.val from before)] at pass
      exact Nat.lt_of_not_ge (of_decide_eq_false pass)
    · rename_i after_
      rw [if_neg (show ¬j.val< i.val from after_)] at pass
      simpa using pass
  · intro good j
    by_cases ja : j∈A
    · have low := good j ja
      simp only [written,decide_eq_true ja,Bool.true_and,lower,readScore]
      by_cases before : j< i
      · rw [if_pos before] at low; rw [if_pos (show j.val< i.val from before)]; exact decide_eq_false (Nat.not_le_of_lt low)
      · rw [if_neg before] at low; rw [if_neg (show ¬j.val< i.val from before)]; simp [low]
    · simp [written,ja]

theorem envEq {m : ℕ} (w : Shrink.Window m) : context (window w)=DegreeScan.env w := by
  simp [context,window,DegreeScan.env,(split ..).1,(split ..).2,show (write w.1).length=m by simp [write],joined]

theorem stepEq {m : ℕ} (G : Family m) (q : ℕ) (X : Finset (Fin m)) (w : Shrink.Window m) :
    advance q (write X) (window w) (DegreeScan.table (Shrink.degree (Shrink.pool G w)))=window (Shrink.step G q X w) := by
  simp only [advance,window,(split ..).1,(split ..).2,show (write w.2).length=m by simp [write],cardEq,chosen,
    met,joined,difference,Shrink.step]
  split <;> rfl

end Ssc.ShrinkWord


