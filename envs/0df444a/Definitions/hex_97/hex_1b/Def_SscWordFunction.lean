-- Prove2me | Definitions.hex_97.hex_1b.Def_SscWordFunction
-- name    : SscWordFunction
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:16.025919+00:00
-- url     : https://prove2.me/theorems/971b68a1-6ade-5603-a2e5-09a38fa5b939
-- title:
--   Composition of polynomial word computations
-- statement:
--   A uniform register construction gathers the results of a finite list of routines on the original inputs and executes an outer routine.

import Definitions.hex_10.hex_15.Def_SscWordProcedureInit
import Mathlib.Data.Finset.Lattice.Fold

namespace Ssc.WordCode.WordFunction

open WordProcedure Resources

/-- A polynomial finite-stack routine computing a specified function of its argument words. -/
structure Routine {n : ℕ} (f : Store n→List Bool) where
  width : ℕ
  op : Operation width n
  runs (x : Store n) : op.eval x=f x

def checked {n w} (p : Operation w n) : Routine p.eval := ⟨w,p,fun _=>rfl⟩

def Routine.convert {n} {f g : Store n→List Bool} (p : Routine f) (h : ∀s,f s=g s) : Routine g :=
  ⟨p.width,p.op,fun s=>(p.runs s).trans (h s)⟩

def argument {n : ℕ} (i : Fin n) : Routine (fun x=>x i) :=
  ⟨n+0+0,exportWord (n:=n) (t:=0) (idle (w:=0)) (visible n 0 i),fun s=>initialInput s i⟩

def word {v w} (i : Fin v) : List Bool→WordProcedure.Command v w
  | [] => clearAt i
  | b::bs => (word i bs).thenDo (pushAt i b)

theorem wrote {v w} (i : Fin v) (bs : List Bool) (s : Store v) : (word (w:=w) i bs).eval s i=bs := by
  induction bs with
  | nil => simp [word]
  | cons b bs ih => simp [word,ih]

def literal {n : ℕ} (bits : List Bool) : Routine (fun _ : Store n=>bits) :=
  let i := scratch n 1 0
  ⟨n+1+0,exportWord (n:=n) (t:=1) (word (w:=0) i bits) i,fun s=>wrote i bits _⟩

private def inputs (n m : ℕ) := visible n (m+1)
private def slot (n m : ℕ) (j : Fin m) := scratch n (m+1) j.castSucc
private def out (n m : ℕ) := scratch n (m+1) (Fin.last m)

private theorem apart {n m} (i : Fin n) (j : Fin m) : inputs n m i≠slot n m j := separate i j.castSucc

private theorem slotInj {n m} : Function.Injective (slot n m) :=
  fun _ _ e=>Fin.castSucc_injective _ ((scratch n (m+1)).injective e)

section Composition

variable {n m : ℕ} {g : Fin m→Store n→List Bool} {f : Store m→List Bool}
variable (p : Routine f) (q : ∀i,Routine (g i))

private def space := max p.width (Finset.univ.sup (fun j=>(q j).width))

private theorem enough (j : Fin m) : (q j).width≤space p q :=
  (Finset.le_sup (f:=fun j=>(q j).width) (Finset.mem_univ j)).trans (le_max_right ..)

private def readOne (j : Fin m) : WordProcedure.Command (n+(m+1)) (space p q) :=
  call ((q j).op.place (Fin.castLEEmb (enough p q j))) (slot n m j) (inputs n m)

private def gather (ls : List (Fin m)) := WordProcedure.sequence (ls.map (readOne p q))

private theorem gathered (ls : List (Fin m)) (s : Store (n+(m+1))) (j : Fin m) :
    (gather p q ls).eval s (slot n m j)=if j∈ls then g j (s ∘ inputs n m) else s (slot n m j) := by
  induction ls generalizing s with
  | nil => simp [gather]
  | cons i ls ih =>
    let t := Function.update s (slot n m i) (g i (s ∘ inputs n m))
    have run : (readOne p q i).eval s=t := by simp [readOne,Operation.place,(q i).runs,t]
    have same : t ∘ inputs n m=s ∘ inputs n m := by
      funext v; exact Function.update_of_ne (apart v i) ..
    change (gather p q ls).eval ((readOne p q i).eval s) (slot n m j)=_
    rw [run,ih,same]
    by_cases hit : j∈ls
    · simp [hit]
    · by_cases eq : j=i
      · subst j; simp [hit,t]
      · simp [hit,eq,t,Function.update_of_ne ((slotInj (n:=n)).ne eq)]

/-- Each input routine reads the same original bank. Its result goes into a separate
temporary register; the outer routine is invoked once on the complete vector. -/
def compose : Routine (fun x=>f (fun j=>g j x)) := by
  let list := List.finRange m
  let P := p.op.place (Fin.castLEEmb (le_max_left p.width (Finset.univ.sup (fun j=>(q j).width))))
  let c := (gather p q list).thenDo (call P (out n m) (slot n m))
  let op := exportWord (n:=n) (t:=m+1) c (out n m)
  refine ⟨_,op,?_⟩
  intro x
  let s := initial (m+1) x
  let t := (gather p q list).eval s
  have input : s ∘ inputs n m=x := funext (initialInput x)
  have args : t ∘ slot n m=fun j=>g j x := by
    funext j
    have h := gathered p q list s j
    simpa [t,list,input] using h
  change (Function.update t (out n m) (p.op.eval (t ∘ slot n m))) (out n m)=_
  rw [Function.update_self,args,p.runs]

end Composition

end Ssc.WordCode.WordFunction


