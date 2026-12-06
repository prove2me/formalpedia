-- Prove2me | Definitions.hex_ac.hex_1f.Def_SscDegreeScan
-- name    : SscDegreeScan
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:09.421429+00:00
-- url     : https://prove2.me/theorems/ac1fd39f-fc14-5ea8-9691-117aab311b36
-- title:
--   Streaming membership degrees
-- statement:
--   Update a table of binary occurrence counters as small members are enumerated.

import Definitions.hex_59.hex_ba.Def_SscShrink
import Definitions.hex_14.hex_2e.Def_SscCoverTests
import Definitions.hex_a2.hex_69.Def_SscFamilyStream

namespace Ssc.DegreeScan

open D1 WordCode WordFunction WordRecords SetMask CoverMasks TapeTask

def table {m : ℕ} (g : Fin m→ℕ) := packed (fun i=>PascalTape.digit (m+1) (g i))
def base (m : ℕ) := arrayWords m (fun _=>PascalTape.zero (m+1))
def env {m : ℕ} (w : Shrink.Window m) := framed (write w.1) (write (w.1∪w.2))
def accepts (e s : List Bool) := contained s.length (start e) s && contained s.length s (rest e)
def advance (e acc s : List Bool) := arrayWords s.length (fun j=>
  let old := PackingPair.index j acc
  if accepts e s && atBit s j then BinaryMagnitude.applyWord .add (s.length+1) old (PascalTape.one (s.length+1)) else old)
def bump {m : ℕ} (w : Shrink.Window m) (S : Finset (Fin m)) (g : Fin m→ℕ) (i : Fin m) :=
  if Shrink.accepts w S ∧ i∈S then g i+1 else g i

theorem atIndex {m : ℕ} (g : Fin m→ℕ) (i : Fin m) : PackingPair.index i.val (table g)=PascalTape.digit (m+1) (g i) :=
  PackingScore.atIndex _ i

theorem width {m : ℕ} (g : Fin m→ℕ) : (table g).length≤m*(2*(m+1)+1) :=
  DirectoryBudget.array _ (m+1) (fun _=>(PascalTape.digitWidth ..).le)

theorem initial (m : ℕ) : base m=table (fun _ : Fin m=>0) := arrayEq _ _ (fun _=>PascalTape.zeroEq _)

theorem acceptsEq {m : ℕ} (w : Shrink.Window m) (S : Finset (Fin m)) :
    accepts (env w) (write S)=decide (Shrink.accepts w S) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change accepts (env w) (write S)=true ↔ w.1⊆S ∧ S⊆w.1∪w.2
  simp only [accepts,env,(split ..).1,(split ..).2,show (write S).length=m by simp [write],
    containedEq,Bool.and_eq_true,decide_eq_true_eq]

theorem update {m : ℕ} (alu : BinaryMagnitude.Sound) (w : Shrink.Window m) (g : Fin m→ℕ) (S : Finset (Fin m)) :
    advance (env w) (table g) (write S)=table (bump w S g) := by
  unfold advance
  rw [show (write S).length=m by simp [write]]
  apply arrayEq
  intro i
  rw [atIndex,acceptsEq,written,PascalTape.oneEq]
  by_cases h : Shrink.accepts w S ∧ i∈S
  · simp only [Bool.and_eq_true,decide_eq_true_eq,bump,if_pos h]
    exact PascalTape.add alu _ _ _
  · simp only [Bool.and_eq_true,decide_eq_true_eq,bump,if_neg h]

def state (s : State) := threeWords (s 0) (s 1) (advance (s 0) (s 2) (s 1))

noncomputable def startWord {b : ℕ} {m : Store b→ℕ} (M : Number m) : Routine (fun s=>base (m s)) :=
  writeArray (BinaryMagnitude.pad (literal []) (lift (plus M (constant 1)))) M

noncomputable def code (alu : BinaryMagnitude.Sound) : ∀i,Routine (fun s=>state s i) := by
  let E := argument (0:Fin 3)
  let S := argument (1:Fin 3)
  let table := argument (2:Fin 3)
  let M := size S
  let compatible := conj (subsetWord M (firstWord E) S) (subsetWord M S (tailWords E))
  let j := headIndex 3
  let enabled := conj (lift compatible) (get (lift S) j)
  let old := selectWord (lift table) j
  let p := lift (plus M (constant 1))
  let one := BinaryMagnitude.pad (literal [true]) p
  let added := BinaryMagnitude.calculate .add p old one
  let col := writeArray (whenTrue enabled added old) M
  apply arguments E S (col.convert ?_)
  intro s
  simp only [state,advance,accepts,Fin.tail_cons,Fin.cons_zero,lengthNat,PascalTape.one]
  rfl

def count {m : ℕ} (w : Shrink.Window m) (xs : List (Finset (Fin m))) (i : Fin m) :=
  (xs.filter (fun T=>decide (Shrink.accepts w T ∧ i∈T))).length

theorem accumulated {m : ℕ} (alu : BinaryMagnitude.Sound) (w : Shrink.Window m) (xs : List (Finset (Fin m))) (g : Fin m→ℕ) :
    xs.foldl (fun a S=>advance (env w) a (write S)) (table g)=table (fun i=>g i+count w xs i) := by
  induction xs generalizing g with
  | nil => simp [count]
  | cons T ts ih =>
    rw [List.foldl_cons,update alu,ih]
    apply congrArg table
    funext i
    by_cases hit : Shrink.accepts w T ∧ i∈T <;> simp [count,bump,hit] <;> omega

theorem totals {m : ℕ} (alu : BinaryMagnitude.Sound) (w : Shrink.Window m) (G : Family m) (down : Downward G) :
    (FamilyCursor.stream G).foldl (fun a S=>advance (env w) a (write S)) (base m)=table (Shrink.degree (Shrink.pool G w)) := by
  obtain ⟨enumerated,unique,_⟩ := FamilyCursor.allMembers G down
  rw [initial,accumulated alu]
  apply congrArg table
  funext i
  let pred := fun T=>decide (Shrink.accepts w T ∧ i∈T)
  let xs := FamilyCursor.stream G
  have counted := List.toFinset_card_of_nodup (unique.filter pred)
  change ((xs.filter pred).toFinset).card=(xs.filter pred).length at counted
  rw [List.toFinset_filter] at counted
  change 0+(xs.filter pred).length=_
  rw [Nat.zero_add,←counted]
  change xs.toFinset=G at enumerated
  rw [enumerated]
  apply congrArg Finset.card
  ext T
  simp [pred,Shrink.degree,Shrink.pool,and_assoc]

end Ssc.DegreeScan


