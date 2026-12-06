-- Prove2me | Definitions.hex_c1.hex_bd.Def_SscPacketVertex
-- name    : SscPacketVertex
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:30.890418+00:00
-- url     : https://prove2.me/theorems/c1bdc073-2faa-5db7-9d6a-092784434dc6
-- title:
--   Return a packet vertex and release its working space
-- statement:
--   Keep the next cursor, coefficient and immutable caller fields.

import Definitions.hex_ba.hex_48.Def_SscPacketInstall
import Definitions.hex_84.hex_c7.Def_SscWorkflowWindow
import Definitions.hex_e3.hex_72.Def_SscWipe

namespace Ssc.D1.PacketVertex

open WordCode WordCode.Block WordCode.Resources PacketInstall

set_option maxRecDepth 8192

def saved : List (Fin 32) := [1,8,9,10]
def keep := ([0,11]++saved).map caller
def wires : List (Fin 32×Fin PacketConvert.Size) := [(0,PacketConvert.io 0),(11,PacketConvert.slots 5)]
def outputs := Wiring.program caller callee wires
def close := seq outputs (Wipe.except keep)
def routine := StackCode.Workflow.window callee PacketInstall.prepare PacketConvert.routine close

theorem closePoly : Poly close := poly_seq (Wiring.poly _ _ _) (Wipe.polynomial _)

private theorem small1 (s : Store 8) : PacketHead.small.proc.result s 1=s 1 :=
  (PacketHead.parse.frame 1 (by decide) _).trans (PortGather.program.frame 1 (by decide) s)

attribute [local irreducible] TowerWords.program PacketHead.small

theorem headSaved (s : Store 32) (i : Fin 32) (hi : i∈saved) : PacketHead.prepare.proc.result s i=s i := by
  let a := (Allocation.place PacketHead.first PacketHead.small).proc.result s
  let b := PacketHead.loadWords.proc.result a
  have few : i=1 ∨ i=8 ∨ i=9 ∨ i=10 := by simpa only [saved,List.mem_cons,List.not_mem_nil,or_false] using hi
  have far : ¬∃j,PacketHead.words j=i := by rcases few with rfl|rfl|rfl|rfl <;> decide
  have keep_ : i∉PacketHead.loadWords.writes := by rcases few with rfl|rfl|rfl|rfl <;> decide
  have last := Allocation.away PacketHead.words b (TowerWords.program.proc.result (b ∘ PacketHead.words)) i far
  change (Allocation.place PacketHead.words TowerWords.program).proc.result b i=s i
  apply last.trans ((PacketHead.loadWords.frame i keep_ a).trans ?_)
  rcases few with rfl|rfl|rfl|rfl
  · exact (Allocation.atPort PacketHead.first s (PacketHead.small.proc.result (s ∘ PacketHead.first)) 1).trans
      (small1 _)
  · exact Allocation.away PacketHead.first s (PacketHead.small.proc.result (s ∘ PacketHead.first)) 8 (by decide)
  · exact Allocation.away PacketHead.first s (PacketHead.small.proc.result (s ∘ PacketHead.first)) 9 (by decide)
  · exact Allocation.away PacketHead.first s (PacketHead.small.proc.result (s ∘ PacketHead.first)) 10 (by decide)

theorem setupSaved (s : Store Size) (i : Fin 32) (hi : i∈saved) :
    PacketInstall.prepare.proc.result s (caller i)=s (caller i) := by
  let a := (Allocation.place caller PacketHead.prepare).proc.result s
  exact (Wiring.away callee caller routes _ (fun j=>disjoint j i) a).trans
    ((Allocation.atPort caller s (PacketHead.prepare.proc.result (s ∘ caller)) i).trans (headSaved _ i hi))

structure Result (s out : Store Size) (payload value : List Bool) : Prop where
  cursor : out (caller 0)=payload
  coefficient : out (caller 11)=value
  preserved : ∀i∈saved,out (caller i)=s (caller i)
  cleared : ∀j,j∉keep → out j=[]

attribute [local irreducible] PacketInstall.prepare PacketConvert.close

theorem finish (s : Store Size) (o : Store PacketConvert.Size) (tail value : List Bool)
    (next : o (PacketConvert.io 0)=tail) (val : o (PacketConvert.slots 5)=value) :
    Result s (close.proc.result (Allocation.overlay callee (PacketInstall.prepare.proc.result s) o)) tail value := by
  let a := PacketInstall.prepare.proc.result s
  let t := Allocation.overlay callee a o
  let b := outputs.proc.result t
  have copied (i : Fin 32) (j : Fin PacketConvert.Size) (hw : Wiring.lookup i wires=some j) :
      b (caller i)=o j := (Wiring.routed caller callee (fun u v=>(disjoint v u).symm) wires t hw).trans (Allocation.atPort callee a o j)
  have ret (i : Fin 32) (inc : i∈[0,11]++saved) :
      close.proc.result t (caller i)=b (caller i) := by
    change (Wipe.except keep).proc.result b (caller i)=_
    have ok : caller i∈keep := List.mem_map.mpr ⟨i,inc,rfl⟩
    rw [Wipe.result,if_pos ok]
  have same (i : Fin 32) (h : i∈saved) : close.proc.result t (caller i)=s (caller i) := by
    have none_ : Wiring.lookup i wires=none := by
      simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> rfl
    rw [ret i (List.mem_append_right _ h)]
    have no := Wiring.read caller callee (fun u v=>(disjoint v u).symm) wires t i
    rw [none_] at no
    exact no.trans ((Allocation.away callee a o (caller i) (by rintro ⟨j,e⟩; exact disjoint j i e)).trans (setupSaved s i h))
  refine ⟨(ret 0 (by decide)).trans ((copied 0 _ rfl).trans next),
    (ret 11 (by decide)).trans ((copied 11 _ rfl).trans val),same,?_⟩
  intro j hj
  exact (Wipe.result keep b j).trans (if_neg hj)

theorem bounded {B : ℕ} {s out : Store Size} {tail value : List Bool} (r : Result s out tail value)
    (input : Fits s B) (cursor : tail.length≤B) (answer : value.length≤B) : Fits out B := by
  intro j
  by_cases h : j∈keep
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp hi with hi|hi
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl
      · rw [r.cursor]; exact cursor
      · rw [r.coefficient]; exact answer
    · rw [r.preserved i hi]; exact input _
  · rw [r.cleared j h]; simp

end Ssc.D1.PacketVertex


