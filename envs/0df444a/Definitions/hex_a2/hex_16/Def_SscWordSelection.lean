-- Prove2me | Definitions.hex_a2.hex_16.Def_SscWordSelection
-- name    : SscWordSelection
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:31.750882+00:00
-- url     : https://prove2.me/theorems/a216941f-9281-57ad-a1e7-2c4ae5c204a3
-- title:
--   Selection of indices in their original order
-- statement:
--   Counts and writes the indices satisfying a polynomial Boolean test, with exact correspondence to the increasing enumeration of the filtered finite set.

import Definitions.hex_f0.hex_83.Def_SscWordArray
import Definitions.hex_0e.hex_7a.Def_SscPlacement

namespace Ssc.WordCode.WordSelection

open WordFunction WordRecords

def indices (n : ℕ) (p : ℕ→Bool) := (List.range n).filter p
def table (n : ℕ) (p : ℕ→Bool) := stream ((indices n p).map natWord) []

theorem kept (ls : List ℕ) (p : ℕ→Bool) (g : ℕ→List Bool) :
    ls.flatMap (fun i=>if p i then g i else [])=(ls.filter p).flatMap g := by
  induction ls with
  | nil => rfl
  | cons x xs ih => cases ok : p x <;> simp [ok,ih]

theorem concatenate (ls : List ℕ) :
    ls.flatMap (fun i=>framed (natWord i) [])=stream (ls.map natWord) [] := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    rw [List.flatMap_cons,ih]
    change framed (natWord i) []++stream (ls.map natWord) []=framed (natWord i) (stream (ls.map natWord) [])
    simp [framed,List.append_assoc]

noncomputable def collect {n} {p : Store (n+1)→Bool} {d : Store n→ℕ} (P : Truth p) (D : Number d) :
    Routine (fun s=>table (d s) (fun i=>p (Fin.cons (natWord i) s))) :=
  let i := size (argument (0:Fin (n+1)))
  let emit := whenTrue P (framedWord i (literal [])) (literal [])
  (tabulate emit D).convert (fun s=>by
    simp only [Fin.cons_zero,lengthNat,table,indices,kept,concatenate])

noncomputable def count {n} {p : Store (n+1)→Bool} {d : Store n→ℕ} (P : Truth p) (D : Number d) :
    Number (fun s=>(indices (d s) (fun i=>p (Fin.cons (natWord i) s))).length) :=
  let emit := whenTrue P (literal [true]) (literal [])
  (size (tabulate emit D)).convert (fun s=>by
    apply congrArg natWord
    change ((List.range (d s)).flatMap (fun i=>if p (Fin.cons (natWord i) s) then [true] else [])).length=_
    rw [kept]; simp [indices])

def members (n : ℕ) (p : ℕ→Bool) := Finset.univ.filter (fun j : Fin n=>p j.val)

theorem ordered (n : ℕ) (p : ℕ→Bool) :
    let F := members n p
    (List.finRange F.card).map (fun j=>(F.orderEmbOfFin rfl j).val)=indices n p := by
  let F := members n p
  have sorted : F.sort=(List.finRange n).filter (p ∘ Fin.val) := by
    apply F.sortedLT_sort.eq_of_mem_iff
    · exact ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
    · intro j; simp [F,members,Function.comp_def]
  have order := F.listMap_orderEmbOfFin_finRange rfl
  have all : (List.finRange n).map Fin.val=List.range n := by simp
  change (List.finRange F.card).map (fun j=>(F.orderEmbOfFin rfl j).val)=_
  rw [show (fun j=>(F.orderEmbOfFin rfl j).val)=Fin.val ∘ F.orderEmbOfFin rfl from rfl,
    ←List.map_map,order,sorted,←List.filter_map,all]
  rfl

theorem cardinal (n : ℕ) (p : ℕ→Bool) : (indices n p).length=(members n p).card := by
  rw [←ordered]
  simp

theorem lookup (n : ℕ) (p : ℕ→Bool) (j : Fin (members n p).card) :
    D1.PackingPair.index j.val (table n p)=natWord (((members n p).orderEmbOfFin rfl j).val) := by
  unfold table
  rw [←ordered,List.map_map,←List.ofFn_eq_map]
  exact D1.PackingScore.atIndex _ j

end Ssc.WordCode.WordSelection


