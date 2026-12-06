-- Prove2me | Definitions.hex_3b.hex_4e.Def_SscWordCall
-- name    : SscWordCall
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:23.304826+00:00
-- url     : https://prove2.me/theorems/3b4ebe6d-d4cc-51cf-86f2-335494f4e107
-- title:
--   Pass arguments and return results
-- statement:
--   Run a private machine with fixed input and output wiring and clear its temporary words on return.

import Definitions.hex_84.hex_c7.Def_SscWorkflowWindow
import Definitions.hex_66.hex_29.Def_SscWiring
import Definitions.hex_e3.hex_72.Def_SscWipe

namespace Ssc.StackCode.Workflow.WordCall

open WordCode WordCode.Block WordCode.Resources

/-- Input and output wiring between private working registers and a public interface. -/
structure Layout (v h n : ℕ) where
  inner : Fin v ↪ Fin n
  outer : Fin h ↪ Fin n
  disjoint : ∀i j,inner i≠outer j
  inputs : List (Fin v × Fin h)
  outputs : List (Fin h × Fin v)

def setup {v h n} (L : Layout v h n) := Wiring.program L.inner L.outer L.inputs
def returnFields {v h n} (L : Layout v h n) := Wiring.program L.outer L.inner L.outputs
def keep {v h n} (L : Layout v h n) := (List.finRange h).map L.outer
def finish {v h n} (L : Layout v h n) := seq (returnFields L) (Wipe.except (keep L))
def routine {v h n} (L : Layout v h n) (p : Routine (v+3)) := window L.inner (setup L) p (finish L)

theorem input {v h n} (L : Layout v h n) (s : Store n) {i j} (wire : Wiring.lookup i L.inputs=some j) :
    (setup L).proc.result s (L.inner i)=s (L.outer j) := Wiring.routed _ _ L.disjoint _ s wire

theorem unchanged {v h n} (L : Layout v h n) (s : Store n) (j : Fin h) :
    (setup L).proc.result s (L.outer j)=s (L.outer j) := Wiring.away _ _ _ _ (fun i=>L.disjoint i j) s

theorem setupStable {v h n} (L : Layout v h n) : Stable (setup L) := by
  unfold setup
  induction L.inputs with
  | nil => exact stable_skip
  | cons a xs ih => exact growth_seq ih (assign_stable _ _)

theorem polys {v h n} (L : Layout v h n) : Poly (setup L) ∧ Poly (finish L) :=
  ⟨Wiring.poly _ _ _,poly_seq (Wiring.poly _ _ _) (Wipe.polynomial _)⟩

def returned {v h n} (L : Layout v h n) (s : Store n) (o : Store v) :=
  (finish L).proc.result (Allocation.overlay L.inner ((setup L).proc.result s) o)

theorem fields {v h n} (L : Layout v h n) (s : Store n) (o : Store v) (j : Fin h) :
    returned L s o (L.outer j)=(Wiring.lookup j L.outputs).elim (s (L.outer j)) o := by
  let a := (setup L).proc.result s
  let b := Allocation.overlay L.inner a o
  let c := (returnFields L).proc.result b
  have valid : L.outer j∈keep L := List.mem_map.mpr ⟨j,by simp,rfl⟩
  have write := Wiring.read L.outer L.inner (fun i k=>(L.disjoint k i).symm) L.outputs b j
  change (Wipe.except (keep L)).proc.result c (L.outer j)=_
  rw [Wipe.result,if_pos valid]
  have frame : b (L.outer j)=s (L.outer j) :=
    (Allocation.away L.inner a o _ (by rintro ⟨i,e⟩; exact L.disjoint i j e)).trans (unchanged L s j)
  cases w : Wiring.lookup j L.outputs with
  | none => rw [w] at write; exact write.trans frame
  | some i => rw [w] at write; exact write.trans (Allocation.atPort L.inner a o i)

theorem cleared {v h n} (L : Layout v h n) (s : Store n) (o : Store v) (i : Fin n) (j : i∉keep L) :
    returned L s o i=[] := (Wipe.result _ _ _).trans (if_neg j)

theorem bounded {v h n B} (L : Layout v h n) (s : Store n) (o : Store v)
    (inputFit : Fits s B) (outputFit : ∀i j,Wiring.lookup i L.outputs=some j → (o j).length≤B) :
    Fits (returned L s o) B := by
  intro k; by_cases h : k∈keep L
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [fields]; cases w : Wiring.lookup i L.outputs with
    | none => exact inputFit _
    | some j => exact outputFit i j w
  · rw [cleared L s o k h]; simp

end Ssc.StackCode.Workflow.WordCall


