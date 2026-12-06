-- Prove2me | Definitions.hex_54.hex_4b.Def_SscGridPorts
-- name    : SscGridPorts
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:42.238004+00:00
-- url     : https://prove2.me/theorems/544b8d19-0d5b-54e7-9f14-ebdea30aec16
-- title:
--   Matching block variables to graph ports
-- statement:
--   Prefix sums place each Boolean variable at one row port and one column port.

import Definitions.hex_7d.hex_08.Def_SscSegments
import Definitions.hex_be.hex_8f.Def_SscPredicateNetwork
import Mathlib.Data.List.Perm.Basic

namespace Ssc.GridPorts

open D1 Segments

abbrev Widths := ℕ→ℕ→ℕ
def rowSize (z : ℕ) (f : Widths) (p : ℕ) := offset (f p) z
def total (z : ℕ) (f : Widths) := offset (rowSize z f) z
def address (z : ℕ) (f : Widths) (p q : ℕ) := offset (rowSize z f) p+offset (f p) q
def unitSlots (z : ℕ) (f : Widths) (p q : ℕ) := (List.range (f p q)).map (fun t=>address z f p q+t)
def row (z : ℕ) (f : Widths) (p : ℕ) := concat z (unitSlots z f p)
def column (z : ℕ) (f : Widths) (q : ℕ) := concat z (fun p=>unitSlots z f p q)

theorem slots (f : ℕ→ℕ) (n v : ℕ) :
    concat n (fun j=>(List.range (f j)).map (fun t=>v+offset f j+t))=(List.range (offset f n)).map (v+·) := by
  induction n with
  | zero => simp [concat]
  | succ n ih =>
    rw [concatNext,ih,next,List.range_add,List.map_append,List.map_map]
    simp [Function.comp_def,Nat.add_assoc]

theorem rowEq (z : ℕ) (f : Widths) (p : ℕ) :
    row z f p=(List.range (rowSize z f p)).map (offset (rowSize z f) p+·) := slots (f p) z _

theorem allRows (z : ℕ) (f : Widths) : concat z (row z f)=List.range (total z f) := by
  simp_rw [funext (rowEq z f)]
  simpa [total] using slots (rowSize z f) z 0

theorem transpose {α β γ : Type} (ps : List α) (qs : List β) (f : α→β→List γ) :
    (ps.flatMap (fun p=>qs.flatMap (f p))).Perm (qs.flatMap (fun q=>ps.flatMap (fun p=>f p q))) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (List.flatMap_append_perm qs (f p) (fun q=>ps.flatMap (fun r=>f r q)))

theorem allColumns (z : ℕ) (f : Widths) : (concat z (column z f)).Perm (List.range (total z f)) := by
  rw [←allRows]
  exact (transpose (List.range z) (List.range z) (unitSlots z f)).symm

def promote (e i : ℕ) : Option (Fin e) := if h : i<e then some ⟨i,h⟩ else none
def ports (e : ℕ) (ids : List ℕ) := ids.filterMap (promote e)

theorem finAll (e : ℕ) : ports e (List.range e)=List.finRange e := by
  rw [ports,show List.range e=(List.finRange e).map Fin.val by simp,List.filterMap_map]
  have same : (fun i : Fin e=>promote e i.val) = some := by funext i; simp [promote]
  change (List.finRange e).filterMap (fun i=>promote e i.val)=_
  rw [same,List.filterMap_some]

theorem collected (n e : ℕ) (ids : ℕ→List ℕ) :
    (List.finRange n).flatMap (fun j=>ports e (ids j.val))=ports e (concat n ids) := by
  unfold concat ports
  rw [show List.range n=(List.finRange n).map Fin.val by simp,List.flatMap_map,List.filterMap_flatMap]

def input (s z : ℕ) (f : Widths) (L R : Fin z→List Bool) : D1.Input :=
  ⟨s,total z f+1,1,z,z,total z f,fun p=>ports (total z f) (row z f p.val),
    fun q=>ports (total z f) (column z f q.val),L,R⟩

theorem partitions (s z : ℕ) (f : Widths) (L R : Fin z→List Bool) :
    let I := input s z f L R
    ((List.finRange z).flatMap I.leftPort).Perm (List.finRange I.edges) ∧
      ((List.finRange z).flatMap I.rightPort).Perm (List.finRange I.edges) := by
  dsimp only [input]
  rw [collected,collected,allRows,finAll,←finAll (total z f)]
  exact ⟨.refl _,(allColumns z f).filterMap _⟩

theorem fit {z : ℕ} {f : Widths} {p q t : ℕ} (hp : p<z) (hq : q<z) (ht : t<f p q) :
    address z f p q+t<total z f := by
  rw [address,Nat.add_assoc]
  exact inside hp (inside hq ht)

def readAt {e : ℕ} (x : Fin e→Bool) (i : ℕ) := (promote e i).elim false x

theorem readList {e : ℕ} (x : Fin e→Bool) (ids : List ℕ) (valid : ∀i∈ids,i<e) :
    (ports e ids).map x=ids.map (readAt x) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have hv := valid i (List.mem_cons_self ..)
    have tail : ∀t∈ids,t<e := fun t h=>valid t (List.mem_cons_of_mem _ h)
    simpa only [ports,List.filterMap_cons,promote,dif_pos hv,List.map_cons,readAt,Option.elim_some] using congrArg (List.cons (x ⟨i,hv⟩)) (ih tail)

def bits {z : ℕ} {f : Widths} (x : Fin (total z f)→Bool) (p q : ℕ) :=
  (unitSlots z f p q).map (readAt x)

theorem bitsLength {z : ℕ} {f : Widths} (x : Fin (total z f)→Bool) (p q : ℕ) :
    (bits x p q).length=f p q := by simp [bits,unitSlots]

theorem rowBits {z : ℕ} {f : Widths} (x : Fin (total z f)→Bool) (p : Fin z) :
    (ports (total z f) (row z f p.val)).map x=concat z (bits x p.val) := by
  rw [readList]
  · simp only [row,concat,List.map_flatMap]; rfl
  · intro i hi
    obtain ⟨q,hq,t,ht,rfl⟩ := (by simpa only [row,concat,List.mem_flatMap,unitSlots,List.mem_map,List.mem_range,exists_prop] using hi : ∃q,q<z ∧ ∃t,t<f p.val q ∧ address z f p.val q+t=i)
    exact fit p.isLt hq ht

theorem columnBits {z : ℕ} {f : Widths} (x : Fin (total z f)→Bool) (q : Fin z) :
    (ports (total z f) (column z f q.val)).map x=concat z (fun p=>bits x p q.val) := by
  rw [readList]
  · simp only [column,concat,List.map_flatMap]; rfl
  · intro i hi
    obtain ⟨p,hp,t,ht,rfl⟩ := (by simpa only [column,concat,List.mem_flatMap,unitSlots,List.mem_map,List.mem_range,exists_prop] using hi : ∃p,p<z ∧ ∃t,t<f p q.val ∧ address z f p q.val+t=i)
    exact fit hp q.isLt ht

end Ssc.GridPorts


