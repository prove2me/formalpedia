-- Prove2me | Definitions.hex_5b.hex_80.Def_SscWordSequence
-- name    : SscWordSequence
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:55.490468+00:00
-- url     : https://prove2.me/theorems/5b80c77e-5128-57cf-bfe5-fc359537042b
-- title:
--   Straight-line word programs
-- statement:
--   A finite program updates word registers using verified primitives and preserves the public register semantics.

import Definitions.hex_b3.hex_fc.Def_SscBinaryWord
import Definitions.hex_d8.hex_67.Def_SscWordAllocation

namespace Ssc.WordCode.WordSequence

open Block Resources

/-- A straight-line instruction reads two register words and replaces the destination word. -/
structure Instruction (v : ℕ) where
  op : BinaryWord.Primitive
  dst : Fin v
  left : Fin v
  right : Fin v

def port (v : ℕ) : Fin v ↪ Fin (v+5) := Fin.castAddEmb 5
def scratch (v : ℕ) : Fin 5 ↪ Fin (v+5) := Fin.natAddEmb v

@[simp] theorem separate {v} (i : Fin v) (j : Fin 5) : port v i≠scratch v j := by
  intro h; have e := congrArg Fin.val h; change i.val=v+j.val at e; have := i.isLt; omega

def step {v} (c : Instruction v) : Block (v+5) := series [
  assign (scratch v 0) (port v c.left),assign (scratch v 1) (port v c.right),
  Allocation.place (scratch v) c.op.code,assign (port v c.dst) (scratch v 2)]

def eval {v} (c : Instruction v) (s : Store v) := Function.update s c.dst (c.op.eval (s c.left) (s c.right))

def code {v} (cs : List (Instruction v)) := series (cs.map step)

theorem poly {v} (cs : List (Instruction v)) : Poly (code cs) := by
  apply series_poly; intro b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  exact poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _) (poly_seq (Allocation.polynomial _ i.op.polynomial)
    (poly_seq (assign_poly _ _) poly_skip)))

theorem visible {v} (s : Store (v+5)) (c : Instruction v) :
    (step c).proc.result s ∘ port v=eval c (s ∘ port v) := by
  let a := (assign (scratch v 1) (port v c.right)).proc.result ((assign (scratch v 0) (port v c.left)).proc.result s)
  let b := (Allocation.place (scratch v) c.op.code).proc.result a
  have x : a (scratch v 0)=s (port v c.left) := by
    simp only [a,assign,Proc.assign_result,Function.update_of_ne ((scratch v).injective.ne (by decide : (0:Fin 5)≠1)),Function.update_self]
  have y : a (scratch v 1)=s (port v c.right) := by simp [a,assign]
  have out : b (scratch v 2)=c.op.eval (s (port v c.left)) (s (port v c.right)) := by
    have p := (Allocation.atPort (scratch v) a (c.op.code.proc.result (a ∘ scratch v)) 2).trans (c.op.correct (a ∘ scratch v))
    change b (scratch v 2)=c.op.eval (a (scratch v 0)) (a (scratch v 1)) at p
    rwa [x,y] at p
  funext j
  by_cases eq : j=c.dst
  · subst j
    change Function.update b (port v c.dst) (b (scratch v 2)) (port v c.dst)=eval c (s ∘ port v) c.dst
    simpa only [eval,Function.update_self,Function.comp_apply] using out
  · have safe : port v j∉(step c).writes := by
      simp [step,series,seq,skip,assign,Allocation.place,Finset.mem_map,(port v).injective.ne eq]
      exact fun i _=>(separate j i).symm
    simpa only [Function.comp_apply,eval,Function.update_of_ne eq] using (step c).frame _ safe s

theorem run {v} (cs : List (Instruction v)) (s : Store (v+5)) :
    (code cs).proc.result s ∘ port v=cs.foldl (fun t c=>eval c t) (s ∘ port v) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change (code cs).proc.result ((step c).proc.result s) ∘ port v=cs.foldl _ (eval c (s ∘ port v))
    rw [ih,visible]

end Ssc.WordCode.WordSequence


