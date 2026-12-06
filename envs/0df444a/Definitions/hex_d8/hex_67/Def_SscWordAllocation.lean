-- Prove2me | Definitions.hex_d8.hex_67.Def_SscWordAllocation
-- name    : SscWordAllocation
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:18.570635+00:00
-- url     : https://prove2.me/theorems/d867bf5c-cbdc-538c-aed5-be4acde41750
-- title:
--   Relocating and linking finite word programs
-- statement:
--   A computable injection of register addresses embeds a word program and preserves every nonlocal register, with polynomial instruction bounds.

import Definitions.hex_77.hex_aa.Def_SscWordResourceBounds

namespace Ssc.WordCode.Allocation

open OAI.Algorithms.SubexponentialSAT
open ListRegisterProgram (port temp wordStore)

def stackMap {v V} (e : Fin v ↪ Fin V) : Fin (v+3)→Fin (V+3) :=
  Fin.addCases (fun i => port (e i)) (temp V)

@[simp] theorem logical {v V} (e : Fin v ↪ Fin V) (i : Fin v) : stackMap e (port i)=port (e i) := by
  simp [stackMap,ListRegisterProgram.port]
@[simp] theorem scratch {v V} (e : Fin v ↪ Fin V) (i : Fin 3) : stackMap e (temp v i)=temp V i := by
  simp [stackMap,ListRegisterProgram.temp]

theorem injective {v V} (e : Fin v ↪ Fin V) : Function.Injective (stackMap e) := by
  intro i j
  refine Fin.addCases (m:=v) (n:=3) (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (m:=v) (n:=3) (fun b => ?_) (fun b => ?_) j
  · change stackMap e (port a)=stackMap e (port b) → port a=port b
    simp
  · change stackMap e (port a)=stackMap e (temp v b) → _
    simp
  · change stackMap e (temp v a)=stackMap e (port b) → _
    simp
  · change stackMap e (temp v a)=stackMap e (temp v b) → temp v a=temp v b
    simp

/-- Update just the allocated registers at a subroutine return. This function describes
the final store. The executed code addresses each allocated register directly. -/
def locate {v V} (e : Fin v ↪ Fin V) (i : Fin V) := (List.finRange v).find? (fun j => decide (e j=i))

def overlay {v V} (e : Fin v ↪ Fin V) (s : Store V) (t : Store v) : Store V :=
  fun i => match locate e i with | none => s i | some j => t j

@[simp] theorem atPort {v V} (e : Fin v ↪ Fin V) (s : Store V) (t : Store v) (i : Fin v) :
    overlay e s t (e i)=t i := by
  unfold overlay locate
  cases h : (List.finRange v).find? (fun j => decide (e j=e i)) with
  | none =>
    have absurd := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp at absurd
  | some j =>
    have hit : decide (e j=e i)=true := List.find?_some (p:=fun z : Fin v => decide (e z=e i)) h
    have eq : e j=e i := of_decide_eq_true hit
    rw [e.injective eq]
theorem away {v V} (e : Fin v ↪ Fin V) (s : Store V) (t : Store v) (i : Fin V) (h : ¬∃j,e j=i) :
    overlay e s t i=s i := by
  unfold overlay locate
  have none : (List.finRange v).find? (fun j => decide (e j=i))=none := by
    apply List.find?_eq_none.mpr
    intro j _
    simpa using (show e j≠i from fun eq=>h ⟨j,eq⟩)
  rw [none]

theorem overlaySource {v V} (e : Fin v ↪ Fin V) (s : Store V) : overlay e s (s ∘ e)=s := by
  funext i
  by_cases h : ∃j,e j=i
  · obtain ⟨j,rfl⟩ := h; simp
  · exact away e s _ i h

private theorem merged {v V} (e : Fin v ↪ Fin V) (s : Store V) (t : Store v) (before after : Flags) :
    StructuredCalls.embedState id (stackMap e) (asState before s) (asState after t)=asState after (overlay e s t) := by
  let l := StructuredCalls.embedState id (stackMap e) (asState before s) (asState after t)
  have registers : l.regs=after := by
    funext i
    exact StructuredCalls.embedState_register id _ _ _ Function.injective_id i
  have banks_ : l.stacks=wordStore (overlay e s t) := by
    funext i
    refine Fin.addCases (m:=V) (n:=3) (fun a=>?_) (fun a=>?_) i
    · change l.stacks (port a)=wordStore _ (port a)
      rw [ListRegisterProgram.wordStore_port]
      by_cases im : ∃j,e j=a
      · obtain ⟨j,rfl⟩ := im
        rw [atPort,←logical]
        exact (StructuredCalls.embedState_stack id _ (asState before s) (asState after t) (injective e) (port j)).trans (ListRegisterProgram.wordStore_port t j)
      · have absent : ¬∃j,stackMap e j=port a := by
          rintro ⟨j,h⟩
          revert h
          refine Fin.addCases (m:=v) (n:=3) (fun b=>?_) (fun b=>?_) j
          · change stackMap e (port b)=port a → False
            exact fun h => im ⟨b,by simpa using h⟩
          · change stackMap e (temp v b)=port a → False; simp
        rw [away e s _ a im]
        exact (StructuredCalls.embedState_stack_frame id _ (asState before s) (asState after t) _ absent).trans (ListRegisterProgram.wordStore_port s a)
    · change l.stacks (temp V a)=wordStore _ (temp V a)
      rw [ListRegisterProgram.wordStore_temp,←scratch e]
      exact (StructuredCalls.embedState_stack id _ (asState before s) (asState after t) (injective e) (temp v a)).trans (ListRegisterProgram.wordStore_temp t a)
  exact congrArg₂ StructuredProgram.State.mk registers banks_

def placeProc {v V} (e : Fin v ↪ Fin V) (p : Proc v) : Proc V where
  code := .call (ProgramLinking.liftProgram (StructuredCalls.compiled p.code 0 0) id (stackMap e))
  result s := overlay e s (p.result (s ∘ e))
  bound s := p.bound (s ∘ e)+1
  run s flags := by
    obtain ⟨n,hn,f,ev⟩ := p.run (s ∘ e) flags
    have bitTrace := StructuredCalls.compiled_halt_trace ev 0 0
    have placed := StructuredCalls.eval_call_lifted _ id (stackMap e) (asState flags s) Function.injective_id (injective e) bitTrace
    rw [merged,overlaySource,merged] at placed
    exact ⟨n+1,by omega,f,placed⟩

def place {v V} (e : Fin v ↪ Fin V) (b : Block v) : Block V where
  proc := placeProc e b.proc
  writes := b.writes.map e
  frame j h := by
    intro s
    change overlay e s (b.proc.result (s ∘ e)) j=s j
    by_cases inside : ∃i,e i=j
    · obtain ⟨i,rfl⟩ := inside
      rw [atPort]; exact b.frame i (by simpa using h) (s ∘ e)
    · exact away e s _ j inside

open Resources

theorem growth {v V} (e : Fin v ↪ Fin V) {b : Block v} {g} (h : Growth b g) : Growth (place e b) g := by
  intro n s hn hs i
  change (overlay e s (b.proc.result (s ∘ e)) i).length≤n+g
  by_cases im : ∃j,e j=i
  · obtain ⟨j,rfl⟩ := im
    rw [atPort]; exact h n (s ∘ e) hn (fun a=>hs (e a)) j
  · rw [away e s _ i im]; have := hs i; omega

theorem polynomial {v V} (e : Fin v ↪ Fin V) {b : Block v} (h : Poly b) : Poly (place e b) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.add .size (.add p (.const 1)),?_⟩
  intro n s hn hs
  obtain ⟨price,fit⟩ := hp n (s ∘ e) hn (fun j=>hs (e j))
  refine ⟨?_,?_⟩
  · change b.proc.bound (s ∘ e)+1≤n+(p.eval n+1); omega
  · intro i
    change (overlay e s (b.proc.result (s ∘ e)) i).length≤n+(p.eval n+1)
    by_cases im : ∃j,e j=i
    · obtain ⟨j,rfl⟩ := im; rw [atPort]; have := fit j; omega
    · rw [away e s _ i im]; have := hs i; omega

end Ssc.WordCode.Allocation


