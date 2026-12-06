-- Prove2me | Definitions.hex_cf.hex_01.Def_SscUnrankWord
-- name    : SscUnrankWord
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:22.828584+00:00
-- url     : https://prove2.me/theorems/cf01cf81-54a0-596f-904c-9d212fb0f446
-- title:
--   Physical subset decoder
-- statement:
--   Compute binomial coefficients and the successive rank subtractions on the verified word machine.

import Definitions.hex_45.hex_d4.Def_SscUnrankCursor
import Definitions.hex_14.hex_2e.Def_SscCoverTests
import Definitions.hex_c3.hex_93.Def_SscCursorCost

namespace Ssc.UnrankWord

open D1 WordCode WordFunction WordRecords SetMask CoverTests CoverQueryTask TapeTask

def pack (p : ℕ) (a : UnrankCursor.Acc) := rawWords (natWord a.quota) (PascalTape.digit p a.rank) a.suffix
def step (n i : ℕ) (rec_ : List Bool) :=
  let k := (entry rec_ 0).length
  let j := entry rec_ 1
  let tail := entry rec_ 2
  let v := PascalTape.digit (n+1) ((n-i-1).choose k)
  if 0<k ∧ bitsValue v≤bitsValue j then rawWords (natWord (k-1)) (BinaryMagnitude.applyWord .sub (n+1) j v) (true::tail)
  else rawWords (natWord k) j (false::tail)

theorem value (p j : ℕ) (bound : j<2^p) : bitsValue (PascalTape.digit p j)=j := by
  rw [PascalTape.digit,BinaryMagnitude.valueEncoding,ZMod.val_natCast,Nat.mod_eq_of_lt bound]

theorem difference (alu : BinaryMagnitude.Sound) (p j c : ℕ) (below : c≤j) :
    BinaryMagnitude.applyWord .sub p (PascalTape.digit p j) (PascalTape.digit p c)=PascalTape.digit p (j-c) := by
  rw [BinaryMagnitude.computed alu]
  unfold PascalTape.digit
  rw [BinaryMagnitude.valueEncoding,BinaryMagnitude.valueEncoding]
  change (TapeCodec.residue p).write (((j:ZMod (2^p)).val:ZMod (2^p))-((c:ZMod (2^p)).val:ZMod (2^p)))=_
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,←Nat.cast_sub below]

theorem exactStep (alu : BinaryMagnitude.Sound) (n i : ℕ) (a : UnrankCursor.Acc) (bound : a.rank<2^(n+1)) :
    step n i (pack (n+1) a)=pack (n+1) (UnrankCursor.move (n-i-1) a) := by
  have small : (n-i-1).choose a.quota<2^(n+1) := by
    have lim := (Nat.choose_le_two_pow (n-i-1) a.quota).trans (Nat.pow_le_pow_right (by decide : 1≤2) (show n-i-1≤n by omega))
    rw [pow_succ]; have hp := Nat.two_pow_pos n; omega
  simp only [step,pack,atZero,atOne,atTwo,lengthNat,value _ _ bound,value _ _ small,UnrankCursor.move]
  split
  · rename_i yes; simp only [difference alu _ _ _ yes.2]
  · rfl

def worker (s : Store 5) := step (s 2).length (s 0).length (s 1)
noncomputable def stepCode (alu : BinaryMagnitude.Sound) : Routine worker := by
  let n := size (argument (2:Fin 5))
  let i := size (argument (0:Fin 5))
  let a := argument (1:Fin 5)
  let k := size (arg a 0)
  let rank := arg a 1
  let suffix := arg a 2
  let p := plus n (constant 1)
  let v := PascalTape.choose alu p (ChildMembership.minus (ChildMembership.minus n i) (constant 1)) k
  let take := conj (strict (constant 0) k) (BinaryMagnitude.atMost alu v rank)
  let yes := triple (ChildMembership.minus k (constant 1)) (BinaryMagnitude.calculate .sub p rank v) (join (literal [true]) suffix)
  let no := triple k rank (join (literal [false]) suffix)
  apply (whenTrue take yes no).convert
  intro s
  simp only [worker,step,Bool.and_eq_true,decide_eq_true_eq,List.cons_append,List.nil_append]

def limit (n k : ℕ) := 2*k+2*(n+1)+2*n+3
def start (s : Store 3) := rawWords (s 1) (WordChunk.padded ((s 0).length+1) (s 2)) []
def decoded (s : Store 3) := entry (WordFold.run worker s (start s) (s 0).length (limit (s 0).length (s 1).length)) 2

noncomputable def decoder (alu : BinaryMagnitude.Sound) : Routine decoded := by
  let n := size (argument (0:Fin 3))
  let k := size (argument (1:Fin 3))
  let r := argument (2:Fin 3)
  let p := plus n (constant 1)
  let two := constant (n:=3) 2
  let c := plus (plus (plus (times two k) (times two p)) (times two n)) (constant 3)
  let a := triple (argument 1) (BinaryMagnitude.pad r p) (literal [])
  exact arg (WordFold.routine (stepCode alu) a n c) 2

theorem decode (alu : BinaryMagnitude.Sound) (n k : ℕ) (x : List Bool) (bound : bitsValue x<2^(n+1)) :
    decoded (threeWords (natWord n) (natWord k) x)=(UnrankCursor.finish n ⟨k,bitsValue x,[]⟩).suffix := by
  let s := threeWords (natWord n) (natWord k) x
  let a : UnrankCursor.Acc := ⟨k,bitsValue x,[]⟩
  let state := UnrankCursor.seen n a
  have init : start s=pack (n+1) (state 0) := by
    change rawWords _ (WordChunk.padded ((natWord n).length+1) x) _=rawWords _ (PascalTape.digit (n+1) (bitsValue x)) _
    rw [lengthNat,BinaryMagnitude.padEncoding]; rfl
  have update (i : ℕ) (_hi : i<n) : worker (Fin.cons (natWord i) (Fin.cons (pack (n+1) (state i)) s))=pack (n+1) (state (i+1)) := by
    have sub := (UnrankCursor.bounded n a i).2.1
    change step (natWord n).length (natWord i).length (pack (n+1) (state i))=_
    rw [lengthNat,lengthNat]
    exact exactStep alu n i _ (sub.trans_lt bound)
  have size (i : ℕ) (hi : i≤n) : (pack (n+1) (state i)).length≤limit n k := by
    obtain ⟨quota,_,len⟩ := UnrankCursor.bounded n a i
    change (state i).quota≤k at quota
    change (state i).suffix.length=0+i at len
    rw [pack,CursorTask.rawLength,lengthNat,PascalTape.digitWidth]; unfold limit; omega
  have loop := WordFold.trace worker s (fun i=>pack (n+1) (state i)) n (limit n k) update size
  rw [←init] at loop
  change entry (WordFold.run worker s (start s) (natWord n).length (limit (natWord n).length (natWord k).length)) 2=_
  rw [lengthNat,lengthNat,loop]
  change entry (pack (n+1) (UnrankCursor.seen n a n)) 2=_
  rw [UnrankCursor.completed,pack,atTwo]

end Ssc.UnrankWord


