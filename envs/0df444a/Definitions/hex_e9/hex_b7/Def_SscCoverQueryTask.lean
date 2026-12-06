-- Prove2me | Definitions.hex_e9.hex_b7.Def_SscCoverQueryTask
-- name    : SscCoverQueryTask
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:38.45015+00:00
-- url     : https://prove2.me/theorems/e9b7caaa-6b39-5ef8-b02a-6061b2071695
-- title:
--   Bounded inclusion–exclusion accumulation
-- statement:
--   Scan masks, add or subtract each summand and recover the exact nonnegative answer from the final residue.

import Definitions.hex_ca.hex_1e.Def_SscAssignmentTask
import Definitions.hex_10.hex_d1.Def_SscCoverCountTape

namespace Ssc.CoverQueryTask

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverMasks CoverCountTape

def context {m n : ℕ} (sets : Fin m→Finset (Fin n)) := rawWords (natWord n) (natWord m) (matrix sets)
def request {m n : ℕ} (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ) := rawWords (write W) (write J) (natWord r)
def entry (a : List Bool) (i : ℕ) := PackingPair.index i a
def arg {n : ℕ} {x : Store n→List Bool} (X : Routine x) (i : ℕ) : Routine (fun s=>entry (x s) i) := selectWord X (constant i)
@[simp] theorem atZero (a b c : List Bool) : entry (rawWords a b c) 0=a := PackingScore.atIndex (threeWords a b c) (0:Fin 3)
@[simp] theorem atOne (a b c : List Bool) : entry (rawWords a b c) 1=b := PackingScore.atIndex (threeWords a b c) (1:Fin 3)
@[simp] theorem atTwo (a b c : List Bool) : entry (rawWords a b c) 2=c := PackingScore.atIndex (threeWords a b c) (2:Fin 3)

def lengthX (s : State) := (entry (s 0) 0).length
def lengthJ (s : State) := (entry (s 0) 1).length
def width (s : State) := tally (lengthX s) (atBit (entry (s 1) 0))
def zeros (w : ℕ) := WordChunk.padded w []
def beginState (s : State) := threeWords (framed (s 0) (s 1)) (framed (zeros (width s)) (PascalTape.zero (lengthJ s+1))) []

noncomputable def beginCode : ∀i,Routine (fun s=>beginState s i) :=
  let ctx := argument (0:Fin 3)
  let q := argument (1:Fin 3)
  let len := ones (arg q 0) (size (arg ctx 0))
  let p := plus (size (arg ctx 1)) (constant 1)
  arguments (framedWord ctx q) (framedWord (BinaryMagnitude.pad (literal []) len) (BinaryMagnitude.pad (literal []) p)) (literal [])

theorem zeroCursor (w : ℕ) : zeros w=AssignmentTask.cursor w 0 := by
  unfold zeros AssignmentTask.cursor
  rw [BinaryMagnitude.padDigits,Nat.zero_mod]
  rfl

theorem beginCorrect {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ) :
    beginState (threeWords (context sets) (request W J r) [])=
      AssignmentTask.state (framed (context sets) (request W J r)) W.card 0 (encode _ (total sets W J r 0)) [] := by
  have count := tallyCard (atBit (write W)) W (fun i=>by simp [written])
  simp only [beginState,AssignmentTask.state,width,lengthX,lengthJ,context,request,threeWords,Matrix.cons_val_zero,
    Matrix.cons_val_one,atZero,atOne,lengthNat,count,zeroCursor,CoverCountTape.initial sets W J r]

noncomputable def fold (s : State) :=
  let ctx := start (s 0)
  let q := rest (s 0)
  let n := (entry ctx 0).length
  let m := (entry ctx 1).length
  let D := SubsetTape.scatter n (entry q 0) (s 1)
  CoverCountTape.advance n m (entry q 2).length (entry ctx 2) D (entry q 1) (s 2)

noncomputable def foldCode (alu : BinaryMagnitude.Sound) : Routine fold :=
  let ctx := firstWord (argument (0:Fin 3))
  let q := tailWords (argument (0:Fin 3))
  let n := size (arg ctx 0)
  let m := size (arg ctx 1)
  let d := SubsetTape.scatterRoutine n (arg q 0) (argument 1)
  routine alu n m (size (arg q 2)) (arg ctx 2) d (arg q 1) (argument 2)

theorem foldCorrect {n m : ℕ} (alu : BinaryMagnitude.Sound) (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n))
    (J : Finset (Fin m)) (r h : ℕ) (small : h<2^W.card) :
    fold (threeWords (framed (context sets) (request W J r)) (AssignmentTask.cursor W.card h) (encode _ (total sets W J r h)))=
      encode _ (total sets W J r (h+1)) := by
  simp only [fold,context,request,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,(split ..).1,(split ..).2,
    atZero,atOne,atTwo,lengthNat,AssignmentTask.cursor,Nat.mod_eq_of_lt small]
  exact advanceTotal alu sets W J r h

def finishState (s : State) := threeWords (start (s 0)) [decide (0<bitsValue (rest (s 1)))] []

def finishCode (alu : BinaryMagnitude.Sound) : ∀i,Routine (fun s=>finishState s i) :=
  let z := tailWords (argument (1:Fin 3))
  let pos := (neg (BinaryMagnitude.atMost alu z (literal []))).convert (fun s=>by
    change [!decide (bitsValue (rest (s 1))≤0)]=[decide (0<bitsValue (rest (s 1)))]
    by_cases h : bitsValue (rest (s 1))=0 <;> simp [h,Nat.pos_iff_ne_zero])
  arguments (firstWord (argument 0)) pos (literal [])

noncomputable def program (alu : BinaryMagnitude.Sound) := TapeTask.sequence (transform beginCode)
  (TapeTask.sequence (AssignmentTask.run (foldCode alu)) (transform (finishCode alu)))

def solutions {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ) :=
  (J.powersetCard r).filter (fun T=>W⊆covered sets T)

theorem countedAnswer {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n))
    (J : Finset (Fin m)) (r : ℕ) (identity : W.powerset.sum (term sets J r)=((solutions sets W J r).card:ℤ)) :
    bitsValue (encode _ (total sets W J r (2^W.card)))=(solutions sets W J r).card := by
  let number := (solutions sets W J r).card
  have bounded : number≤2^m := (Finset.card_filter_le _ _).trans (by
    rw [Finset.card_powersetCard]
    exact (Nat.choose_le_two_pow J.card r).trans (Nat.pow_le_pow_right (by decide) (card_finset_fin_le J)))
  have small : number<2^(m+1) := by rw [pow_succ]; have := Nat.two_pow_pos m; omega
  have full := SubsetTape.enumerate W (fun D=>(term sets J r D:Residue (m+1)))
  rw [CoverCountTape.encode,BinaryMagnitude.valueEncoding,total,full,←Int.cast_sum,identity,Int.cast_natCast]
  exact ZMod.val_natCast_of_lt small

end Ssc.CoverQueryTask


