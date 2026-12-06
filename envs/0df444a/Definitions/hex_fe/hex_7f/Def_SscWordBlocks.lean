-- Prove2me | Definitions.hex_fe.hex_7f.Def_SscWordBlocks
-- name    : SscWordBlocks
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:39.307524+00:00
-- url     : https://prove2.me/theorems/fe7f2b09-1432-52ce-9c19-303c577a5969
-- title:
--   Word programs with explicit write sets
-- statement:
--   Write sets justify nested loops and preserve data in unrelated registers.

import Definitions.hex_a2.hex_66.Def_SscUnaryReader

namespace Ssc.WordCode

open OAI.Algorithms.SubexponentialSAT

def transfer {v} (a b : Fin v) (h : a≠b) : Proc v where
  code := .call (StackRoutines.transferProgram (ListRegisterProgram.port a) (ListRegisterProgram.port b) 0 1)
  result s := Function.update (Function.update s a []) b ((s a).reverse++s b)
  bound s := 3*(s a).length+3
  run s r := by
    have tr := ListRegisterProgram.transfer_run (ListRegisterProgram.port a) (ListRegisterProgram.port b)
      (0 : Fin 2) 1 (by simpa using h) (by decide) r (ListRegisterProgram.wordStore s)
    refine ⟨3*(s a).length+3,le_rfl,BitProgram.readRegs r 0 1 none,.call _ ?_⟩
    simpa [asState,StackRoutines.transferStacks,ListRegisterProgram.wordStore_update,
      StructuredProgram.State.withPC] using tr

/-- Registers that an instruction may write. A counter can be used by an outer loop as
soon as it is absent from this finite set. -/
structure Block (v : ℕ) where
  proc : Proc v
  writes : Finset (Fin v)
  frame (i : Fin v) (away : i∉writes) : Proc.Preserves proc i

namespace Block

def skip {v} : Block v := ⟨Proc.skip,∅,fun j _ => Proc.keeps_skip j⟩
def tail {v} (i : Fin v) : Block v := ⟨Proc.tail i,{i},fun _ h => Proc.keeps_tail (by simpa using h)⟩
def clear {v} (i : Fin v) : Block v := ⟨Proc.clear i,{i},fun _ h => Proc.keeps_clear (by simpa using h)⟩
def push {v} (i : Fin v) (b : Bool) : Block v := ⟨Proc.push i b,{i},fun _ h => Proc.keeps_push (by simpa using h) b⟩
def assign {v} (a b : Fin v) : Block v := ⟨Proc.assign a b,{a},fun _ h => Proc.keeps_assign (by simpa using h) b⟩
def append {v} (a b : Fin v) : Block v := ⟨Proc.append a b,{a},fun _ h => Proc.keeps_append (by simpa using h) b⟩
def moveRev {v} (a b : Fin v) (ne_ : a≠b := by decide) : Block v where
  proc := transfer a b ne_
  writes := {a,b}
  frame j hj := by
    have ha : j≠a := fun e => hj (e ▸ Finset.mem_insert_self _ _)
    have hb : j≠b := fun e => hj (e ▸ by simp)
    intro s
    simp [transfer,ha,hb]

def seq {v} (a b : Block v) : Block v where
  proc := Proc.thenDo a.proc b.proc
  writes := a.writes∪b.writes
  frame j h := Proc.keeps_then (a.frame j (fun hj=>h (Finset.mem_union_left _ hj)))
    (b.frame j (fun hj=>h (Finset.mem_union_right _ hj)))

def series {v} : List (Block v) → Block v
  | [] => skip
  | a::xs => seq a (series xs)

def branch {v} (i : Fin v) (e z o : Block v) : Block v where
  proc := Proc.branch i e.proc z.proc o.proc
  writes := e.writes∪(z.writes∪o.writes)
  frame j h := by
    simp only [Finset.mem_union,not_or] at h
    exact Proc.keeps_branch (e.frame j h.1) (z.frame j h.2.1) (o.frame j h.2.2)

def times {v} (count : Fin v) (b : Block v) (safe : count∉b.writes := by decide) : Block v where
  proc := Proc.countDown count b.proc (b.frame count safe)
  writes := insert count b.writes
  frame j h := by
    simp only [Finset.mem_insert,not_or] at h
    exact Proc.repeat_preserves (b.frame count safe) h.1 (b.frame j h.2)

def unary {v} (src dst flag : Fin v) (hd : src≠dst := by decide) (hf : src≠flag := by decide)
    (df : dst≠flag := by decide) : Block v where
  proc := D1.UnaryReader.program ⟨src,dst,flag,hd,hf,df⟩
  writes := {src,dst,flag}
  frame j h := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact D1.UnaryReader.preserves _ h.1 h.2.1 h.2.2

def storeBit {v} (i : Fin v) (b : Bool) : Block v := seq (clear i) (push i b)

def readPair {v} (i : Fin v) (whenZero whenOne : Block v) : Block v :=
  let take := seq (tail i) (tail i)
  branch i (seq take whenZero) (seq take whenZero) (seq take whenOne)

def drainPairs {v} (i : Fin v) (whenZero whenOne : Block v)
    (hz : i∉whenZero.writes := by decide) (ho : i∉whenOne.writes := by decide) : Block v := by
  let b := readPair i whenZero whenOne
  have less (s : Store v) (ne_ : s i≠[]) : (b.proc.result s i).length < (s i).length := by
    cases h : s i with
    | nil => exact (ne_ h).elim
    | cons x xs =>
      have z := whenZero.frame i hz
      have o := whenOne.frame i ho
      cases x <;> simp [b,readPair,branch,seq,tail,h,Proc.choose,z _,o _]
  refine ⟨Proc.whileNonempty i b.proc (fun s=>(s i).length) less,b.writes,fun j h => ?_⟩
  exact Proc.keeps_while (b.frame j h)

end Block
end Ssc.WordCode


