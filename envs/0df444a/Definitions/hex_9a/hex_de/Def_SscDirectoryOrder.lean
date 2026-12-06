-- Prove2me | Definitions.hex_9a.hex_de.Def_SscDirectoryOrder
-- name    : SscDirectoryOrder
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:10.492377+00:00
-- url     : https://prove2.me/theorems/9ade2044-9c93-58f9-8f80-3235cbedde1f
-- title:
--   Stable order of the two retained vertex lists
-- statement:
--   Connects filtered index streams and concatenation of ordered sides to the fixed finite numberings in the child graph.

import Definitions.hex_ac.hex_d6.Def_SscFilteredPorts
import Definitions.hex_60.hex_32.Def_SscNetworkOrder

namespace Ssc.D1.DirectoryOrder

open WordCode WordFunction WordRecords NetworkOrder

theorem framedAppend (xs ys : List (List Bool)) :
    stream (xs++ys) []=stream xs []++stream ys [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change framed x (stream (xs++ys) [])=framed x (stream xs [])++stream ys []
    rw [ih]; simp [framed,List.append_assoc]

theorem framedMap {α : Type} (xs : List α) (f : α→List Bool) :
    xs.flatMap (fun x=>framed (f x) [])=stream (xs.map f) [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih]
    change framed (f x) []++stream (xs.map f) []=framed (f x) (stream (xs.map f) [])
    simp [framed,List.append_assoc]

def selectedWords (n : ℕ) (p : ℕ→Bool) (f : ℕ→List Bool) :=
  (List.range n).flatMap (fun i=>if p i then framed (f i) [] else [])

theorem selected {n} (pred : Fin n→Prop) [DecidablePred pred] (p : ℕ→Bool) (f : ℕ→List Bool)
    (same : ∀i : Fin n,p i.val=true ↔ pred i) :
    let order := (fin n).whereTrue pred
    selectedWords n p f=packed (fun j=>f (order.decode j).val.val) := by
  let F := Finset.univ.filter pred
  have ok (i : Fin n) : p i.val=true ↔ i∈F := by simpa [F] using same i
  have take := FilteredPorts.ordered F p ok
  unfold selectedWords
  rw [WordSelection.kept,framedMap]
  change stream ((WordSelection.indices n p).map f) []=_
  rw [←take,List.map_map]
  unfold packed
  rw [List.ofFn_eq_map]; rfl

theorem selectedSize {n} (pred : Fin n→Prop) [DecidablePred pred] (p : ℕ→Bool)
    (same : ∀i : Fin n,p i.val=true ↔ pred i) :
    (WordSelection.indices n p).length=((fin n).whereTrue pred).size :=
  FilteredPorts.count (Finset.univ.filter pred) p (fun i=>by simpa using same i)

theorem both {α β : Type} (l : Numbered α) (r : Numbered β) (f : α⊕β→List Bool) :
    packed (fun i=>f ((l.either r).decode i))=
      packed (fun i=>f (.inl (l.decode i)))++packed (fun i=>f (.inr (r.decode i))) := by
  let g (i : Fin (l.size+r.size)) := f ((l.either r).decode i)
  have split := List.ofFn_add (f:=g)
  have lhs (i : Fin l.size) : g (i.castLE (Nat.le_add_right l.size r.size))=f (Sum.inl (l.decode i)) := by
    change f ((l.decode.sumCongr r.decode) (finSumFinEquiv.symm (Fin.castAdd r.size i)))=_
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl
  have rhs (i : Fin r.size) : g (i.natAdd l.size)=f (Sum.inr (r.decode i)) := by
    change f ((l.decode.sumCongr r.decode) (finSumFinEquiv.symm (Fin.natAdd l.size i)))=_
    rw [finSumFinEquiv_symm_apply_natAdd]; rfl
  change stream (List.ofFn g) []=_
  rw [split,framedAppend]
  simp only [lhs,rhs,packed]

end Ssc.D1.DirectoryOrder


