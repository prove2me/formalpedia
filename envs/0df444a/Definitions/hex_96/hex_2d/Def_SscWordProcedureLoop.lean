-- Prove2me | Definitions.hex_96.hex_2d.Def_SscWordProcedureLoop
-- name    : SscWordProcedureLoop
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:13.851721+00:00
-- url     : https://prove2.me/theorems/962da726-64d7-58e8-895e-a37c4b72ab9f
-- title:
--   Conditionals and counted procedure calls
-- statement:
--   Compile branches and bounded iteration and prove their results against pointwise operations on the visible words.

import Definitions.hex_3e.hex_95.Def_SscWordProcedure
import Definitions.hex_b1.hex_14.Def_SscCountedFold

namespace Ssc.WordCode.WordProcedure

open Block Resources

def branchOn {v w} (i : Fin v) (no yes : Command v w) : Command v w where
  code := WordArithmetic.select (visible v w i) (fun b=>if b then yes.code else no.code)
  eval s := if (s i).headD false then yes.eval s else no.eval s
  polynomial := WordArithmetic.selectPoly _ _ (fun b=>by cases b <;> first | exact no.polynomial | exact yes.polynomial)
  result s := by
    rw [CountedFold.selectHead]
    cases h : (s (visible v w i)).headD false <;> simpa only [Function.comp_apply,h,Bool.false_eq_true,if_false,if_true] using
      (show _ from by first | exact no.result s | exact yes.result s)
  released s j := by
    rw [CountedFold.selectHead]
    cases h : (s (visible v w i)).headD false <;> first | exact no.released s j | exact yes.released s j

theorem updateVisible {v w} (s : Store (v+w)) (i : Fin v) (x : List Bool) :
    Function.update s (visible v w i) x ∘ visible v w=Function.update (s ∘ visible v w) i x := by
  funext j
  by_cases eq : j=i
  · subst j; simp
  · simp only [Function.comp_apply,Function.update_of_ne ((visible v w).injective.ne eq),Function.update_of_ne eq]

def guarded {v w} (i : Fin v) (c : Command v w) (keep : ∀s,c.eval s i=s i) : Block (v+w) where
  proc := c.code.proc
  writes := c.code.writes.erase (visible v w i)
  frame j h := by
    by_cases eq : j=visible v w i
    · subst j
      intro s
      exact (congrFun (c.result s) i).trans (keep (s ∘ visible v w))
    · apply c.code.frame
      intro mem; exact h (Finset.mem_erase.mpr ⟨eq,mem⟩)

def iterate {v} (i : Fin v) (f : Store v→Store v) : List Bool→Store v→Store v
  | [],s => s
  | _::xs,s => iterate i f xs (f (Function.update s i xs))

def countedCode {v w} (i : Fin v) (c : Command v w) (keep : ∀s,c.eval s i=s i) :=
  times (visible v w i) (guarded i c keep) (Finset.notMem_erase (visible v w i) c.code.writes)

theorem iterations {v w} (i : Fin v) (c : Command v w) (keep : ∀s,c.eval s i=s i)
    (xs : List Bool) (s : Store (v+w)) (count : s (visible v w i)=xs) :
    let out := (countedCode i c keep).proc.result s
    out ∘ visible v w=iterate i c.eval xs (s ∘ visible v w) ∧
      ∀ j,(out (scratch v w j)).length≤(s (scratch v w j)).length := by
  let e := visible v w
  let b := guarded i c keep
  have safe : e i∉b.writes := Finset.notMem_erase (visible v w i) c.code.writes
  induction xs generalizing s with
  | nil =>
    have eq := (Proc.repeat_empty (e i) b.proc (b.frame _ safe) s count).1
    change (countedCode i c keep).proc.result s=s at eq
    exact eq.symm ▸ ⟨rfl,fun _=>le_rfl⟩
  | cons bit xs ih =>
    let a := Function.update s (e i) xs
    let t := c.code.proc.result a
    have one := (Proc.repeat_step (e i) b.proc (b.frame _ safe) s bit xs count).1
    change (countedCode i c keep).proc.result s=(countedCode i c keep).proc.result t at one
    have view : t ∘ visible v w=c.eval (Function.update (s ∘ visible v w) i xs) :=
      (c.result a).trans (congrArg c.eval (updateVisible s i xs))
    have ct : t (e i)=xs := (congrFun view i).trans ((keep _).trans (Function.update_self ..))
    obtain ⟨out,space⟩ := ih t ct
    dsimp only
    rw [one]
    refine ⟨out.trans (congrArg (iterate i c.eval xs) view),fun j=>?_⟩
    have same : a (scratch v w j)=s (scratch v w j) := Function.update_of_ne (separate i j).symm .. 
    exact (space j).trans ((c.released a j).trans_eq (congrArg List.length same))

def counted {v w} (i : Fin v) (c : Command v w) (keep : ∀s,c.eval s i=s i) (g : ℕ)
    (bound : ∀B s,2≤B → Fits s B → Fits (c.eval s) (B+g)) : Command v w where
  code := countedCode i c keep
  eval s := iterate i c.eval (s i) s
  polynomial := times_poly _ (guarded i c keep) (Finset.notMem_erase (visible v w i) c.code.writes) c.polynomial (c.growth bound)
  result s := (iterations i c keep _ s rfl).1
  released s := (iterations i c keep _ s rfl).2

def operation {v w arity} (c : Command v w) (inp : Fin arity ↪ Fin v) (out : Fin v)
    (f : Store arity→List Bool) (correct : ∀s,c.eval s out=f (s ∘ inp)) : Operation (v+w) arity where
  input := inp.trans (visible v w)
  output := visible v w out
  body := c.code
  eval := f
  polynomial := c.polynomial
  correct s := (congrFun (c.result s) out).trans (correct _)

end Ssc.WordCode.WordProcedure


