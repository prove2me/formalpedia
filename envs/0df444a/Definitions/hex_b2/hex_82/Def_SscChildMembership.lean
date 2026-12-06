-- Prove2me | Definitions.hex_b2.hex_82.Def_SscChildMembership
-- name    : SscChildMembership
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:37.778624+00:00
-- url     : https://prove2.me/theorems/b282a797-200d-5d5b-bc0c-73c0a2600443
-- title:
--   Forward and inverse numbering of child edges
-- statement:
--   Implements child port membership, edge counts, parent-to-child ranks and inverse parent lookup in the fixed order.

import Definitions.hex_c9.hex_18.Def_SscLayoutView
import Definitions.hex_ac.hex_d6.Def_SscFilteredPorts

namespace Ssc.D1.ChildMembership

open WordCode WordFunction WordSelection WordRecords WordProcedure LayoutView PortDirectory

def belongs (col : Bool) (raw : List Bool) (a i g j : ℕ) := decide (wireGroup col raw a i j=g)
def total (col : Bool) (raw : List Bool) (a i g n : ℕ) := (indices n (belongs col raw a i g)).length
def listOf (col : Bool) (raw : List Bool) (a i g n : ℕ) := WordSelection.table n (belongs col raw a i g)

def childCount (raw : List Bool) (a i g n : ℕ) := total false raw a i g n+total true raw a i g n

def childId (col : Bool) (raw : List Bool) (a i g n j : ℕ) :=
  if col then total false raw a i g n+total true raw a i g j else total false raw a i g j

def parent (raw : List Bool) (a i g n j : ℕ) :=
  let left := total false raw a i g n
  if j<left then (PackingPair.index j (listOf false raw a i g n)).length
  else (PackingPair.index (j-left) (listOf true raw a i g n)).length

variable {b : ℕ} {x : Store b→List Bool} {a i g n j : Store b→ℕ}

def matchWire (col : Bool) (X : Routine x) (A : Number a) (I : Number i) (G : Number g) (J : Number j) :
    Truth (fun s=>belongs col (x s) (a s) (i s) (g s) (j s)) := eqTest (wire col X A I J) G

def condition (col : Bool) (X : Routine x) (A : Number a) (I : Number i) (G : Number g) :=
  matchWire col (lift X) (lift A) (lift I) (lift G) (size (argument (0:Fin (b+1))))

noncomputable def countWire (col : Bool) (X : Routine x) (A : Number a) (I : Number i) (G : Number g) (N : Number n) :
    Number (fun s=>total col (x s) (a s) (i s) (g s) (n s)) :=
  (WordSelection.count (condition col X A I G) N).convert (fun s=>by
    simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,total])

noncomputable def wireTable (col : Bool) (X : Routine x) (A : Number a) (I : Number i) (G : Number g) (N : Number n) :
    Routine (fun s=>listOf col (x s) (a s) (i s) (g s) (n s)) :=
  (WordSelection.collect (condition col X A I G) N).convert (fun s=>by
    simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,listOf])

noncomputable def sizeOfChild (X : Routine x) (A : Number a) (I : Number i) (G : Number g) (N : Number n) :
    Number (fun s=>childCount (x s) (a s) (i s) (g s) (n s)) :=
  plus (countWire false X A I G N) (countWire true X A I G N)

noncomputable def newId (col : Bool) (X : Routine x) (A : Number a) (I : Number i) (G : Number g) (N : Number n) (J : Number j) :
    Number (fun s=>childId col (x s) (a s) (i s) (g s) (n s) (j s)) := by
  cases col
  · exact countWire false X A I G J
  · exact plus (countWire false X A I G N) (countWire true X A I G J)

def minus {t : ℕ} {a b : Store t→ℕ} (A : Number a) (B : Number b) : Number (fun s=>a s-b s) :=
  (two (checked (binary BinaryWord.drop)) A B).convert (fun s=>by
    change (natWord (a s)).drop (natWord (b s)).length=_
    simp [natWord])

noncomputable def parentId (X : Routine x) (A : Number a) (I : Number i) (G : Number g) (N : Number n) (J : Number j) :
    Number (fun s=>parent (x s) (a s) (i s) (g s) (n s) (j s)) :=
  let sizeL := countWire false X A I G N
  let l := size (selectWord (wireTable false X A I G N) J)
  let r := size (selectWord (wireTable true X A I G N) (minus J sizeL))
  (chooseNum (PlacementArithmetic.ltTest J sizeL) l r).convert (fun s=>by
    simp only [parent,PackingPair.index,decide_eq_true_eq])

section Correspondence
variable {K : Type} {n a r : ℕ} (L : TileLayout K n a r) (g : Fin r) (lft rgt : ℕ→Bool)
variable (hl : ∀j : Fin n,lft j.val=true ↔ L.rowSide j=g) (hr : ∀j : Fin n,rgt j.val=true ↔ L.colSide j=g)

def inverse (lft rgt : ℕ→Bool) (n j : ℕ) :=
  let m := (indices n lft).length
  if j<m then (PackingPair.index j (WordSelection.table n lft)).length
  else (PackingPair.index (j-m) (WordSelection.table n rgt)).length

include hl hr in
theorem source (j : Fin (L.edgeCount g)) :
    inverse lft rgt n j.val=Sum.elim (fun x=>x.val.val) (fun x=>x.val.val) (L.numberedPorts g j) := by
  obtain ⟨z,rfl⟩ := (L.numberedPorts g).symm.surjective j
  rw [Equiv.apply_symm_apply]
  cases z with
  | inl u =>
    have row := FilteredPorts.leftIndex L g lft hl u.val u.property
    have cnt := FilteredPorts.count (portsIn L.rowSide g) lft (fun i=>by simpa [portsIn] using hl i)
    have index := FilteredPorts.portPosition L.rowSide g lft hl u.val u.property
    have sm : (indices u.val.val lft).length<(indices n lft).length := by
      rw [←index,cnt]; exact ((portNumber L.rowSide g).symm u).isLt
    dsimp only [inverse]
    rw [row,if_pos sm]
    exact FilteredPorts.portSelect L.rowSide g lft hl u.val u.property
  | inr u =>
    have col := FilteredPorts.rightIndex L g lft rgt hl hr u.val u.property
    dsimp only [inverse]
    rw [col,if_neg (by omega),Nat.add_sub_cancel_left]
    exact FilteredPorts.portSelect L.colSide g rgt hr u.val u.property

end Correspondence
end Ssc.D1.ChildMembership


