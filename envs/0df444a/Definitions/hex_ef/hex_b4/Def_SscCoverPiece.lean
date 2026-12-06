-- Prove2me | Definitions.hex_ef.hex_b4.Def_SscCoverPiece
-- name    : SscCoverPiece
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:20.114349+00:00
-- url     : https://prove2.me/theorems/efb44614-7499-5798-b44e-e0d8f2ff974f
-- title:
--   Decoding a single block at a gate
-- statement:
--   Recover the selected incidence positions from their assigned bits.

import Definitions.hex_bb.hex_ee.Def_SscBlockDigits
import Definitions.hex_f0.hex_83.Def_SscWordArray

namespace Ssc.CoverPiece

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverQueryTask CoverTests

structure Piece where
  n : ℕ
  quota : ℕ
  offset : ℕ
  ids : Fin n→ℕ

def Piece.width (p : Piece) := BlockDigits.width p.n p.quota

def Piece.encode (p : Piece) := rawWords (natWord p.offset) (natWord p.width)
  (rawWords (natWord p.n) (natWord p.quota) (packed (fun i=>natWord (p.ids i))))

def selection (p wires : List Bool) :=
  let info := entry p 2
  UnrankWord.decoded (threeWords (entry info 0) (entry info 1)
    (BlockDigits.slice wires (entry p 0).length (entry p 1).length))

def hits (p wires : List Bool) (u : ℕ) :=
  let info := entry p 2
  tally (entry info 0).length (fun j=>atBit (selection p wires) j && decide ((entry (entry info 2) j).length=u))

attribute [local irreducible] UnrankWord.decoded

variable {b : ℕ} {p x : Store b→List Bool} {u : Store b→ℕ}

noncomputable def selectCode (alu : BinaryMagnitude.Sound) (P : Routine p) (X : Routine x) :
    Routine (fun s=>selection (p s) (x s)) := by
  let info := arg P 2
  unfold selection
  exact three (UnrankWord.decoder alu) (arg info 0) (arg info 1) (BlockDigits.sliceCode X (size (arg P 0)) (size (arg P 1)))

noncomputable def countCode (alu : BinaryMagnitude.Sound) (P : Routine p) (X : Routine x) (U : Number u) :
    Number (fun s=>hits (p s) (x s) (u s)) := by
  let info := arg P 2
  let j := headIndex b
  let label := size (selectWord (lift (arg info 2)) j)
  let test := conj (SetMask.get (lift (selectCode alu P X)) j) (eqTest label (lift U))
  apply (number test (size (arg info 0))).convert
  intro s; simp only [hits,Fin.tail_cons,Fin.cons_zero,lengthNat]; rfl

def chosen (p : Piece) (x : List Bool) := read p.n (selection p.encode x)

theorem memRead {n : ℕ} (x : List Bool) (i : Fin n) :
    i∈SetMask.read n x ↔ atBit x i.val=true :=
  ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem counts (p : Piece) (x : List Bool) (u : ℕ) :
    hits p.encode x u=((chosen p x).filter (fun j=>p.ids j=u)).card := by
  unfold hits Piece.encode
  simp only [atZero,atOne,atTwo,lengthNat]
  apply tallyCard
  intro j
  rw [show entry (packed (fun i=>natWord (p.ids i))) j.val=natWord (p.ids j) from PackingScore.atIndex _ j,lengthNat]
  rw [Finset.mem_filter]
  simp only [chosen,memRead,Bool.and_eq_true,decide_eq_true_eq,Piece.encode]

theorem takes (p : Piece) (x : List Bool) :
    selection p.encode x=UnrankWord.decoded (threeWords (natWord p.n) (natWord p.quota)
      (BlockDigits.slice x p.offset p.width)) := by simp only [selection,Piece.encode,atZero,atOne,atTwo,lengthNat]

theorem readBitmap (n : ℕ) (T : Finset (Fin n)) :
    read n (UnrankCursor.bitmap n (T.image Fin.val))=T := by
  ext j
  rw [memRead]
  change atBit (make n (fun i=>decide (i∈T.image Fin.val))) j.val=true ↔ j∈T
  rw [created,decide_eq_true_eq,Finset.mem_image]
  exact ⟨fun ⟨a,ha,e⟩=>(Fin.ext e : a=j) ▸ ha,fun h=>⟨j,h,rfl⟩⟩

end Ssc.CoverPiece


