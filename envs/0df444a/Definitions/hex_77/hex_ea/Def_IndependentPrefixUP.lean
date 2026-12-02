-- Prove2me | Definitions.hex_77.hex_ea.Def_IndependentPrefixUP
-- name    : IndependentPrefixUP
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-02T16:00:57.47952+00:00
-- url     : https://prove2.me/theorems/77eac6c8-9bdb-5ed6-b49a-1076d7a539f3
-- title:
--   Explicit bounded-width binary prefix-address clauses with independent data blocks
-- statement:
--   For b address bits, include the root unit and for each parent p and signed address literal s an auxiliary child u constrained by u iff (p and s) in three clauses. Use one distinct full-width word per valid leaf; add a negative unit for every other word. Guard each unit-free binary clause in a leaf by that leaf's negative activation literal. Data variables occurring in clauses of different valid leaves are disjoint. All indexed gates and all data variables, not just address bits, may be selected.
-- source:
--   Original proof. Independent valid-leaf prefix-address construction and light-leaf collision argument.

import Definitions.hex_ef.hex_b8.Def_GuardedUPBackdoors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log

namespace IndependentPrefixUP
open GuardedUPBackdoors
abbrev Word (b : Nat) := Fin b → Bool
abbrev Key (b : Nat) := Sum (Fin b) ((k : Fin (b+1)) × Word k.val)
abbrev Step (b : Nat) := (k : Fin b) × (Word k.val × Bool)
structure Family (b g d m : Nat) where
  name : Key b ↪ Fin g
  label : Fin m ↪ Word b
  blocks : Fin m → Block d
  distinct : ∀i, ∀p∈blocks i,p.1.1≠p.2.1
  owner : Fin d→Fin m
  separate : ∀i, ∀p∈blocks i,owner p.1.1=i ∧ owner p.2.1=i
namespace Family
variable {b g d m : Nat}
def adr (F : Family b g d m) (i : Fin b) := F.name (.inl i)
def node (F : Family b g d m) {k : Nat} (h : k≤b) (p : Word k) : Fin g := F.name (.inr ⟨⟨k,by omega⟩,p⟩)
def root (F : Family b g d m) := F.node (Nat.zero_le b) Fin.elim0
def endAt (F : Family b g d m) (p : Word b) := F.node le_rfl p
def snoc {k : Nat} (p : Word k) (s : Bool) : Word (k+1) := Fin.lastCases s p
/-- Each child is equivalent to the conjunction of the parent and the signed address bit. -/
def stepRows (F : Family b g d m) (t : Step b) : List (Finset (Lit (Fin g))) :=
  let parent:=F.node t.1.isLt.le t.2.1
  let child:=F.node t.1.isLt (snoc t.2.1 t.2.2)
  let bit:=F.adr t.1
  [{(child,false),(parent,true)}, {(child,false),(bit,t.2.2)}, {(child,true),(parent,false),(bit,!t.2.2)}]
noncomputable def rows (F : Family b g d m) : List (Finset (Lit (Fin g))) := by
  classical exact [{(F.root,true)}] ++ (Finset.univ : Finset (Step b)).toList.flatMap F.stepRows ++
    ((Finset.univ : Finset (Word b)).filter (fun p=>∀ i,F.label i≠p)).toList.map (fun p=>{(F.endAt p,false)})
noncomputable def system (F : Family b g d m) : Address g d m := ⟨F.rows,fun i=>F.endAt (F.label i),F.blocks,F.distinct⟩
end Family
end IndependentPrefixUP


