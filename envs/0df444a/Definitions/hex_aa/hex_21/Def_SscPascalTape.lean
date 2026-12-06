-- Prove2me | Definitions.hex_aa.hex_21.Def_SscPascalTape
-- name    : SscPascalTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:28.707297+00:00
-- url     : https://prove2.me/theorems/aa21571f-14b8-5d6c-88ad-161ee27fd9df
-- title:
--   Pascal rows at fixed binary precision
-- statement:
--   Two rows suffice to compute binomial coefficients modulo a power of two on the verified word machine.

import Definitions.hex_00.hex_70.Def_SscWordFold
import Definitions.hex_f0.hex_83.Def_SscWordArray
import Definitions.hex_68.hex_e7.Def_SscBinaryCompare
import Definitions.hex_e7.hex_b9.Def_SscCoefficientList
import Definitions.hex_7b.hex_cf.Def_SscDirectoryBudget
import Mathlib.Data.Nat.Choose.Bounds

namespace Ssc.PascalTape

open D1 WordCode WordFunction WordRecords WordRing

def digit (p n : ℕ) := (TapeCodec.residue p).write (n:ZMod (2^p))
def row (p k i : ℕ) := packed (fun j : Fin (k+1)=>digit p (i.choose j.val))

theorem get (p k i j : ℕ) (h : j≤k) : PackingPair.index j (row p k i)=digit p (i.choose j) :=
  PackingScore.atIndex (fun x : Fin (k+1)=>digit p (i.choose x.val)) ⟨j,Nat.lt_succ_of_le h⟩

theorem digitWidth (p n : ℕ) : (digit p n).length=p := by simp [digit,TapeCodec.residue]
theorem rowWidth (p k i : ℕ) : (row p k i).length≤(k+1)*(2*p+1) := DirectoryBudget.array _ p (fun _=>(digitWidth p _).le)

theorem add (alu : BinaryMagnitude.Sound) (p a b : ℕ) :
    BinaryMagnitude.applyWord .add p (digit p a) (digit p b)=digit p (a+b) := by
  rw [BinaryMagnitude.computed alu]
  unfold digit
  rw [BinaryMagnitude.valueEncoding,BinaryMagnitude.valueEncoding]
  change (TapeCodec.residue p).write (((a:ZMod (2^p)).val:ZMod (2^p))+((b:ZMod (2^p)).val:ZMod (2^p)))=_
  simp only [ZMod.natCast_zmod_val,Nat.cast_add]

def zero (p : ℕ) := WordChunk.padded p []
def one (p : ℕ) := WordChunk.padded p [true]
theorem zeroEq (p : ℕ) : zero p=digit p 0 := BinaryMagnitude.padEncoding p []
theorem oneEq (p : ℕ) : one p=digit p 1 := BinaryMagnitude.padEncoding p [true]

noncomputable def initial (p k : ℕ) := arrayWords (k+1) (fun j=>if j=0 then one p else zero p)
noncomputable def advance (p k : ℕ) (previous : List Bool) := arrayWords (k+1) (fun j=>if j=0 then one p
  else BinaryMagnitude.applyWord .add p (PackingPair.index (j-1) previous) (PackingPair.index j previous))

theorem root (p k : ℕ) : initial p k=row p k 0 := by
  apply arrayEq
  intro j
  cases j.val with
  | zero => simp only [if_pos,Nat.choose_zero_right]; exact oneEq _
  | succ i => simp only [Nat.succ_ne_zero,if_false,Nat.choose_zero_succ]; exact zeroEq _

theorem next (alu : BinaryMagnitude.Sound) (p k i : ℕ) : advance p k (row p k i)=row p k (i+1) := by
  apply arrayEq
  have advanceAt (t : ℕ) (ht : t≤k) :
      (if t=0 then one p else BinaryMagnitude.applyWord .add p
        (PackingPair.index (t-1) (row p k i)) (PackingPair.index t (row p k i)))=
        digit p ((i+1).choose t) := by
    cases t with
    | zero => simp only [if_pos, Nat.choose_zero_right]; exact oneEq p
    | succ t =>
      rw [if_neg (Nat.succ_ne_zero t),Nat.succ_sub_one,get p k i t (by omega),
        get p k i (t+1) ht,add alu,Nat.choose_succ_succ']
  exact fun j=>advanceAt j.val (Nat.le_of_lt_succ j.isLt)

variable {n : ℕ} {p k : Store n→ℕ} {word : Store n→List Bool}

noncomputable def start (P : Number p) (K : Number k) : Routine (fun s=>initial (p s) (k s)) := by
  let j := size (argument (0:Fin (n+1)))
  let elem := whenTrue (eqTest j (constant 0)) (BinaryMagnitude.pad (literal [true]) (lift P)) (BinaryMagnitude.pad (literal []) (lift P))
  apply (writeArray elem (plus K (constant 1))).convert
  intro s
  simp only [initial,Fin.tail_cons,Fin.cons_zero,lengthNat,decide_eq_true_eq,one,zero]

noncomputable def step (P : Number p) (K : Number k) (A : Routine word) : Routine (fun s=>advance (p s) (k s) (word s)) := by
  let j := size (argument (0:Fin (n+1)))
  let val := BinaryMagnitude.calculate .add (lift P) (selectWord (lift A) (CoefficientList.pred j)) (selectWord (lift A) j)
  let elem := whenTrue (eqTest j (constant 0)) (BinaryMagnitude.pad (literal [true]) (lift P)) val
  apply (writeArray elem (plus K (constant 1))).convert
  intro s
  simp only [advance,Fin.tail_cons,Fin.cons_zero,lengthNat,decide_eq_true_eq,one,PackingPair.index]

noncomputable def choose {m : Store n→ℕ} (alu : BinaryMagnitude.Sound) (P : Number p) (N : Number m) (K : Number k) :
    Routine (fun s=>digit (p s) ((m s).choose (k s))) := by
  let F := step (lift (lift P)) (lift (lift K)) (argument (1:Fin (n+2)))
  let lim := times (plus K (constant 1)) (plus (times (constant 2) P) (constant 1))
  let fold := WordFold.routine F (start P K) N lim
  apply (selectWord fold K).convert
  intro s
  have first := root (p s) (k s)
  have visit := WordFold.trace
    (fun a : Store (n+2)=>advance (p (Fin.tail (Fin.tail a))) (k (Fin.tail (Fin.tail a))) (a 1)) s (row (p s) (k s)) (m s) ((k s+1)*(2*p s+1))
    (fun i _=>by simpa only [Fin.tail_cons,Fin.cons_one,Fin.cons_zero] using next alu (p s) (k s) i)
    (fun i _=>rowWidth ..)
  rw [←first] at visit
  exact (congrArg (PackingPair.index (k s)) visit).trans (get _ _ _ _ le_rfl)

end Ssc.PascalTape


