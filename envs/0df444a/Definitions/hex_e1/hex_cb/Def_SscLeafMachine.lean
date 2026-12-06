-- Prove2me | Definitions.hex_e1.hex_cb.Def_SscLeafMachine
-- name    : SscLeafMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:43.5908+00:00
-- url     : https://prove2.me/theorems/e1cb9d21-cb91-5bd2-beff-f8c5f914d47f
-- title:
--   Complete leaf evaluator
-- statement:
--   Read a graph frame, evaluate its contraction and return the encoded block and the remaining input.

import Definitions.hex_3a.hex_3a.Def_SscLeafInstall
import Definitions.hex_3b.hex_4e.Def_SscWordCall

namespace Ssc.D1.LeafMachine

open WordCode WordCode.Block WordCode.Resources StackCode StackCode.Workflow LeafProduct LeafInstall

set_option maxRecDepth 8192
attribute [local irreducible] LeafFields.prepare LeafSumMachine.routine

def ports : Fin 7 ↪ Fin 32 := ⟨![0,8,9,10,11,30,31],by decide⟩

def api : WordCall.Layout LeafProduct.Size 7 LeafInstall.Size where
  inner := LeafInstall.inner
  outer := ports.trans LeafInstall.outer
  disjoint i j := LeafInstall.separate i _
  inputs := []
  outputs := [(0,data 0),(6,reg 4)]

def routine {q} (M : Machine q) := window LeafInstall.inner LeafInstall.prepare (LeafSumMachine.routine M) (WordCall.finish api)

structure Result (s out : Store LeafInstall.Size) (tail val : List Bool) : Prop where
  next : out (LeafInstall.outer 0)=tail
  value : out (LeafInstall.outer 31)=val
  params : ∀i:Fin 7,i≠0 → i≠6 → out (api.outer i)=s (api.outer i)
  empty : ∀i,(¬∃j,api.outer j=i) → out i=[]

theorem prepared (s : Store LeafInstall.Size) (i : Fin 7) (a : i≠0) (b : i≠6) :
    LeafInstall.prepare.proc.result s (api.outer i)=s (api.outer i) := by
  let h := LeafFields.prepare.proc.result (s ∘ LeafInstall.outer)
  let t := (Allocation.place LeafInstall.outer LeafFields.prepare).proc.result s
  have small : ¬∃j,PacketHead.first j=ports i := by fin_cases i <;> first | contradiction | decide
  have large : ¬∃j,PacketHead.words j=ports i := by fin_cases i <;> first | contradiction | decide
  exact (Wiring.away LeafInstall.inner LeafInstall.outer LeafInstall.wires _ (fun j=>LeafInstall.separate j (ports i)) t).trans
    ((Allocation.atPort LeafInstall.outer s h (ports i)).trans (LeafFields.saved _ _ small large))

attribute [local irreducible] LeafInstall.prepare

theorem output (s : Store LeafInstall.Size) (z : Store LeafProduct.Size) (tail value : List Bool) (cursor : z (data 0)=tail) (ans : z (reg 4)=value) :
    Result s ((WordCall.finish api).proc.result (Allocation.overlay LeafInstall.inner (LeafInstall.prepare.proc.result s) z)) tail value := by
  let a := LeafInstall.prepare.proc.result s
  let o := WordCall.returned api a z
  change Result s o tail value
  refine ⟨(WordCall.fields api a z 0).trans cursor,(WordCall.fields api a z 6).trans ans,?_,?_⟩
  · intro j a0 a6
    have absent : Wiring.lookup j api.outputs=none := by change Wiring.lookup j [(0,data 0),(6,reg 4)]=none; simp [Wiring.lookup,a0,a6]
    have same := WordCall.fields api a z j
    rw [absent] at same
    exact same.trans (prepared s j a0 a6)
  · intro i hi
    apply WordCall.cleared
    intro h; obtain ⟨j,_,eq⟩ := List.mem_map.mp h; exact hi ⟨j,eq⟩

theorem resultFits {B} {s t : Store LeafInstall.Size} {r z : List Bool} (h : Result s t r z) (fit : Fits s B)
    (rest : r.length≤B) (val : z.length≤B) : Fits t B := by
  intro i; by_cases e : ∃j,api.outer j=i
  · obtain ⟨j,rfl⟩ := e
    by_cases a : j=0
    · subst j; change (t (LeafInstall.outer 0)).length≤B; rwa [h.next]
    by_cases b : j=6
    · subst j; change (t (LeafInstall.outer 31)).length≤B; rwa [h.value]
    rw [h.params j a b]; exact fit _
  · rw [h.empty i e]; simp

theorem normalize (D F : ℕ) : ∃ d : ℕ,∀ H n E,2≤H → max (H^D) ((LeafProduct.Size+3)*(H+1)+H^F+1)≤H^d ∧
    (H^D*2^E+H^F+3)*2^n≤H^d*2^(E+n) := by
  let X := Bound.size
  let cost := Bound.add (.add (.add (.mul (.const (LeafProduct.Size+3)) (.add X (.const 1))) (Bracket.powerOf X D)) (Bracket.powerOf X F)) (.const 4)
  obtain ⟨d,h⟩ := cost.power
  refine ⟨d,?_⟩
  intro H n E big
  have cap : (LeafProduct.Size+3)*(H+1)+H^D+H^F+4≤H^d := by simpa only [X,cost,Bound.eval,Bracket.powerOfEval] using h H big
  have overhead : H^F+3≤(H^F+3)*2^E := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (H^F+3) (Nat.one_le_two_pow (n:=E))
  have time_ : H^D*2^E+H^F+3≤H^d*2^E := calc
    _ ≤ H^D*2^E+(H^F+3)*2^E := by omega
    _ = (H^D+(H^F+3))*2^E := (Nat.add_mul ..).symm
    _ ≤ H^d*2^E := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega,?_⟩
  rw [pow_add,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ time_

end Ssc.D1.LeafMachine


