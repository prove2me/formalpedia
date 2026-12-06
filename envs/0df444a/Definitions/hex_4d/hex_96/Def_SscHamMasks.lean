-- Prove2me | Definitions.hex_4d.hex_96.Def_SscHamMasks
-- name    : SscHamMasks
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:20.486395+00:00
-- url     : https://prove2.me/theorems/4d967906-2656-5b03-8206-e2a364d01eca
-- title:
--   Encoding a directed graph and an edge subset
-- statement:
--   Packed endpoint matrices, boundary terminals and edge masks represent the sparsifier input.

import Definitions.hex_60.hex_c5.Def_SscHamWordFlood
import Definitions.hex_e7.hex_5b.Def_SscCoverRestrict

namespace Ssc.HamMasks

open D1 WordCode WordFunction SetMask TapeTask CoverMasks CoverQueryTask CoverTests

def context {m n : ℕ} (src dst : Fin m→Fin n) (G : Finset (Fin m)) :=
  rawWords (natWord n) (natWord m) (rawWords (matrix (fun i=>{src i})) (matrix (fun i=>{dst i})) (write G))
def nSize (ctx : List Bool) := (entry ctx 0).length
def mSize (ctx : List Bool) := (entry ctx 1).length
def mat (ctx : List Bool) (to_ : Bool) := entry (entry ctx 2) (if to_ then 1 else 0)
def ground (ctx : List Bool) := entry (entry ctx 2) 2
def endpoints (ctx s : List Bool) (to_ : Bool) := united (nSize ctx) (mSize ctx) (mat ctx to_) s
def terminals (ctx s : List Bool) := make (nSize ctx) (fun u=>atBit (endpoints ctx s false) u || atBit (endpoints ctx s true) u)
def valid (ctx s : List Bool) :=
  let n := nSize ctx
  let m := mSize ctx
  let r := tally m (atBit s)
  contained m s (ground ctx) && decide (tally n (atBit (endpoints ctx s false))=r) && decide (tally n (atBit (endpoints ctx s true))=r)

variable {b : ℕ} {c s : Store b→List Bool}
def nCode (C : Routine c) : Number (fun x=>nSize (c x)) := size (arg C 0)
def mCode (C : Routine c) : Number (fun x=>mSize (c x)) := size (arg C 1)
def matCode (C : Routine c) (to_ : Bool) : Routine (fun x=>mat (c x) to_) := arg (arg C 2) (if to_ then 1 else 0)
noncomputable def endCode (C : Routine c) (S : Routine s) (to_ : Bool) : Routine (fun x=>endpoints (c x) (s x) to_) :=
  unionWord (nCode C) (mCode C) (matCode C to_) S
noncomputable def termCode (C : Routine c) (S : Routine s) : Routine (fun x=>terminals (c x) (s x)) := by
  let i := headIndex b
  apply (tab (disj (get (lift (endCode C S false)) i) (get (lift (endCode C S true)) i)) (nCode C)).convert
  intro x; simp only [terminals,Fin.tail_cons,Fin.cons_zero,lengthNat]
noncomputable def validCode (C : Routine c) (S : Routine s) : Truth (fun x=>valid (c x) (s x)) :=
  let n := nCode C
  let m := mCode C
  let r := ones S m
  conj (conj (subsetWord m S (arg (arg C 2) 2)) (eqTest (ones (endCode C S false) n) r))
    (eqTest (ones (endCode C S true) n) r)

variable {n m : ℕ} (src dst : Fin m→Fin n) (G S : Finset (Fin m))
theorem imageEq (f : Fin m→Fin n) : covered (fun i=>{f i}) S=S.image f := by
  ext u; simp [covered,eq_comm]

theorem exactEnds (to_ : Bool) : endpoints (context src dst G) (write S) to_=write (S.image (if to_ then dst else src)) := by
  cases to_ <;> simp only [endpoints,context,mat,nSize,mSize,atZero,atOne,atTwo,lengthNat,if_false,if_true,
    Bool.false_eq_true,unionEq,imageEq]

theorem exactTerms : terminals (context src dst G) (write S)=write (HamCuts.terminals src dst S) := by
  simp only [terminals,nSize,context,atZero,lengthNat]
  apply same
  intro u
  change (atBit (endpoints (context src dst G) (write S) false) u.val || atBit (endpoints (context src dst G) (write S) true) u.val)=_
  rw [exactEnds,exactEnds,written,written]
  simp [HamCuts.terminals]

theorem exactValid : valid (context src dst G) (write S)=HamCuts.validBits src dst G S := by
  unfold valid
  rw [exactEnds,exactEnds]
  simp only [context,nSize,mSize,ground,atZero,atOne,atTwo,lengthNat,cardEq,Bool.false_eq_true,if_false,if_true,containedEq,
    HamCuts.validBits]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  tauto

end Ssc.HamMasks


