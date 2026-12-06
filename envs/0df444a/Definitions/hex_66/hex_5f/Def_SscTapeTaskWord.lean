-- Prove2me | Definitions.hex_66.hex_5f.Def_SscTapeTaskWord
-- name    : SscTapeTaskWord
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:23:47.768409+00:00
-- url     : https://prove2.me/theorems/665fb401-bb2c-5448-8e0c-77f92b8954be
-- title:
--   Simultaneous register updates
-- statement:
--   Compile three polynomial word expressions, preserve their simultaneous semantics and clear the temporary registers.

import Definitions.hex_bd.hex_59.Def_SscTapeTask

namespace Ssc.TapeTask

open D1 WordCode WordFunction WordProcedure

def threeWords (a b c : List Bool) : State := ![a,b,c]
def rawWords (a b c : List Bool) := packed (threeWords a b c)

def readSlot (j : Fin 3) : Routine (fun s : Store 1=>PackingPair.index j.val (s 0)) :=
  selectWord (argument 0) (constant j.val)

variable {g : State→State} (G : ∀i,Routine (fun s=>g s i))

def packNew : Routine (fun s=>packed (g s)) := compose (packStore 3) G

def temp := max (packNew G).width (Finset.univ.sup (fun i=>(readSlot i).width))
def put (dst : Fin 3) : Command 3 (temp G) :=
  let bound : (readSlot dst).width≤temp G := (Finset.le_sup (f:=fun i=>(readSlot i).width) (Finset.mem_univ dst)).trans (le_max_right ..)
  call ((readSlot dst).op.place (Fin.castLEEmb bound)) dst ![1]

def writeAll : Command 3 (temp G) :=
  let save := call ((packNew G).op.place (Fin.castLEEmb (le_max_left ..))) 1 id
  save.thenDo ((put G 0).thenDo ((put G 2).thenDo (put G 1)))

theorem afterPut (dst : Fin 3) (s : State) : (put G dst).eval s=Function.update s dst (PackingPair.index dst.val (s 1)) := by
  simp only [put,call_eval,Operation.place,(readSlot dst).runs]
  rfl

theorem output (s : State) : (writeAll G).eval s=g s := by
  let v := packed (g s)
  have equal (j : Fin 3) : PackingPair.index j.val v=g s j := PackingScore.atIndex _ j
  have v0 : PackingPair.index 0 v=g s 0 := equal 0
  have v1 : PackingPair.index 1 v=g s 1 := equal 1
  have v2 : PackingPair.index 2 v=g s 2 := equal 2
  let a := Function.update s 1 v
  let b := Function.update a 0 (g s 0)
  let c := Function.update b 2 (g s 2)
  have e0 : (put G 0).eval a=b := by
    rw [afterPut]; change Function.update a 0 (PackingPair.index 0 v)=_; rw [v0]
  have e2 : (put G 2).eval b=c := by
    rw [afterPut]; change Function.update b 2 (PackingPair.index 2 v)=_; rw [v2]
  have e1 : (put G 1).eval c=g s := by
    rw [afterPut]; change Function.update c 1 (PackingPair.index 1 v)=_; rw [v1]
    funext i; fin_cases i <;> rfl
  change (put G 1).eval ((put G 2).eval ((put G 0).eval (Function.update s 1 ((packNew G).op.eval s))))=g s
  rw [(packNew G).runs s]; exact (congrArg (fun x=>(put G 1).eval ((put G 2).eval x)) e0).trans
    ((congrArg (fun x=>(put G 1).eval x) e2).trans e1)

def transform : Program := primitive (writeAll G)

theorem transformRun : ∃d,∀ B (s : State),2≤B → Resources.Fits s B → Executes (transform G) d B 1 s (g s) := by
  obtain ⟨d,h⟩ := primitiveRun (writeAll G)
  exact ⟨d,fun B s hb fit=>output G s ▸ h B s hb fit⟩

def arguments {f g h : State→List Bool} (F : Routine f) (G : Routine g) (H : Routine h) :
    ∀i,Routine (fun s=>threeWords (f s) (g s) (h s) i) := by
  exact Fin.cases F (Fin.cases G (Fin.cases H (fun j=>Fin.elim0 j)))

end Ssc.TapeTask


