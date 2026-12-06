-- Prove2me | Definitions.hex_f5.hex_81.Def_SscCoverGate
-- name    : SscCoverGate
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:58.037974+00:00
-- url     : https://prove2.me/theorems/f5817c3b-6ca5-5f08-a7c2-699ef611eceb
-- title:
--   Local Set Cover constraints
-- statement:
--   A row counts used sets and a column checks whether each element is selected once.

import Definitions.hex_ef.hex_b4.Def_SscCoverPiece
import Definitions.hex_5b.hex_e4.Def_SscPredicateVertex

namespace Ssc.CoverGate

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverQueryTask CoverTests CoverPiece

structure View where
  column : Bool
  target : List Bool
  quota : ℕ
  blocks : ℕ
  piece : Fin blocks→Piece

def View.encode (v : View) := rawWords [v.column] v.target
  (rawWords (natWord v.quota) (natWord v.blocks) (packed (fun j=>(v.piece j).encode)))

def occurrences (d w : List Bool) (u : ℕ) :=
  let hdr := entry d 2
  (Finset.range (entry hdr 1).length).sum (fun j=>hits (entry (entry hdr 2) j) w u)

def flagValue (b : Bool) : ℕ := if b then 1 else 0

def flagCode {b : ℕ} {v : Store b→Bool} (V : Truth v) : Number (fun s=>flagValue (v s)) :=
  (whenTrue V (constant 1) (constant 0)).convert (fun s=>by cases h : v s <;> simp [h,flagValue])

def gate (d w : List Bool) : Bool :=
  let mask := entry d 1
  let n := mask.length
  if BinaryMagnitude.top (entry d 0) then
    decide (tally n (fun u=> !(decide (occurrences d w u=flagValue (atBit mask u))))=0)
  else decide (tally n (fun u=>decide (0<occurrences d w u))=(entry (entry d 2) 0).length)

noncomputable def countCode {b : ℕ} {d w : Store b→List Bool} {u : Store b→ℕ}
    (alu : BinaryMagnitude.Sound) (D : Routine d) (W : Routine w) (U : Number u) :
    Number (fun s=>occurrences (d s) (w s) (u s)) := by
  let hdr := arg D 2
  let j := headIndex b
  let part := selectWord (lift (arg hdr 2)) j
  apply (sumWords (CoverPiece.countCode alu part (lift W) (lift U)) (size (arg hdr 1))).convert
  intro s; simp only [occurrences,Fin.tail_cons,Fin.cons_zero,lengthNat]; rfl

attribute [local irreducible] occurrences

noncomputable def routine (alu : BinaryMagnitude.Sound) : PredicateVertex.Gate gate := by
  let desc := argument (0:Fin 2)
  let wires := argument (1:Fin 2)
  let mask := arg desc 1
  let n := size mask
  let i := headIndex 2
  let count := countCode alu (lift desc) (lift wires) i
  let bit := get (lift mask) i
  let target := flagCode bit
  let column := none (neg (eqTest count target)) n
  let rows := number (strict (constant 0) count) n
  let row := eqTest rows (size (arg (arg desc 2) 0))
  apply (whenTrue (BinaryMagnitude.front (arg desc 0)) column row).convert
  intro s
  simp only [gate,Fin.tail_cons,Fin.cons_zero,Fin.cons_succ,lengthNat]
  split <;> rfl

def count (v : View) (x : List Bool) (u : ℕ) := Finset.univ.sum
  (fun i=>((chosen (v.piece i) x).filter (fun j=>(v.piece i).ids j=u)).card)

theorem counted (v : View) (w : List Bool) (u : ℕ) : occurrences v.encode w u=count v w u := by
  simp only [occurrences,View.encode,atZero,atOne,atTwo,lengthNat,count]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [show entry (packed (fun j=>(v.piece j).encode)) i.val=(v.piece i).encode from PackingScore.atIndex _ i,counts]

theorem row (v : View) (off : v.column=false) (x : List Bool) : gate v.encode x=true ↔
    (Finset.univ.filter (fun i : Fin v.target.length=>0<count v x i.val)).card=v.quota := by
  have countEq := tallyCard (fun u=>decide (0<count v x u))
    (Finset.univ.filter (fun i : Fin v.target.length=>0<count v x i.val)) (by simp)
  unfold gate
  simp only [counted]
  simp only [View.encode,atZero,atOne,atTwo,lengthNat,off,BinaryMagnitude.top,List.headD_cons,Bool.false_eq_true,if_false,decide_eq_true_eq]
  rw [countEq]

theorem column (v : View) (on_ : v.column=true) (x : List Bool) : gate v.encode x=true ↔
    ∀i : Fin v.target.length,count v x i.val=(if atBit v.target i.val then 1 else 0) := by
  unfold gate
  simp only [counted]
  simp only [View.encode,atZero,atOne,atTwo,lengthNat,on_,BinaryMagnitude.top,List.headD_cons,if_true,decide_eq_true_eq]
  rw [tallyZero]
  simp [flagValue]
  exact ⟨fun h i=>of_decide_eq_true (h i),fun h i=>decide_eq_true (h i)⟩

theorem rowTally (v : View) (off : v.column=false) (x : List Bool) : gate v.encode x=true ↔
    tally v.target.length (fun i=>decide (0<count v x i))=v.quota := by
  unfold gate
  simp only [counted]
  simp only [View.encode,atZero,atOne,atTwo,lengthNat,off,BinaryMagnitude.top,List.headD_cons,Bool.false_eq_true,if_false,decide_eq_true_eq]

theorem colNat (v : View) (on_ : v.column=true) (x : List Bool) : gate v.encode x=true ↔
    ∀i<v.target.length,count v x i=if atBit v.target i then 1 else 0 := by
  rw [column v on_]
  exact ⟨fun h i hi=>h ⟨i,hi⟩,fun h i=>h i.val i.isLt⟩

end Ssc.CoverGate


