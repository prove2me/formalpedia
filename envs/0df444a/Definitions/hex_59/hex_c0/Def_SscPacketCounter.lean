-- Prove2me | Definitions.hex_59.hex_c0.Def_SscPacketCounter
-- name    : SscPacketCounter
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:21.768437+00:00
-- url     : https://prove2.me/theorems/59c0fbd0-c620-56c5-9bf7-f22279cc5a2d
-- title:
--   Counter for packet choices
-- statement:
--   An actual binary counter visits every encoded assignment with separate time and space bounds.

import Definitions.hex_93.hex_7d.Def_SscPacketCallback
import Definitions.hex_df.hex_f8.Def_SscStackWorkflow

namespace Ssc.D1.PacketCounter

open WordCode WordCode.Resources WordRing WordPlan CoefficientProgram PacketTerm PacketCallback StackCode StackCode.Workflow

def increment (v : ℕ) := Assignment.advance (counters v)
def evaluator {v} (K : Kernel v) := Assignment.routine (counters v) (Workflow.word (PacketCallback.body K).proc)

theorem baseSame {v} (s : Store (Scope v)) (j : Fin (Width v)) : (increment v).proc.result s (bank v j)=s (bank v j) :=
  Allocation.away (counters v) s (WordCounter.program.proc.result (s ∘ counters v)) _ (by
    rintro ⟨i,h⟩; exact fb _ _ h)

theorem baseStore {v} (s : Store (Scope v)) : (increment v).proc.result s ∘ bank v=s ∘ bank v := funext (baseSame s)

theorem constant {v} (s : Store (Scope v)) (j : Fin 8) (h : j.val<3) :
    (increment v).proc.result s (fixedPort v j)=s (fixedPort v j) := by
  apply Allocation.away (counters v) s (WordCounter.program.proc.result (s ∘ counters v))
  rintro ⟨i,e⟩
  have eq := (fixedPort v).injective e
  fin_cases i <;> simp [counters] at eq <;> subst j <;> omega

theorem index {v} (s : Store (Scope v)) : s (counters v 0)=s (fixedPort v 3) := rfl

structure Header {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (one : A) (bits rest : List Bool) (rows : List (PacketRow A m)) (target : Fin m→ℕ) (dw : ℕ)
    (s : Store (Scope v)) : Prop where
  frame : Frame (w:=w) (m:=m) K params ops codec one bits (s ∘ bank v)
  rowsWord : s (fixedPort v 0)=rows.flatMap (TapeCodec.row codec m).write++rest
  targetWord : s (fixedPort v 1)=TargetDebit.encoding (List.ofFn target)
  count : (s (fixedPort v 2)).length=rows.length
  width : (s (bank v (aux v 1))).length=dw
  cap : (s (bank v (aux v 4))).length=m+1

theorem preserve {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (one : A) (bits rest : List Bool) (rows : List (PacketRow A m)) (target : Fin m→ℕ) (dw : ℕ) (s : Store (Scope v))
    (h : Header (w:=w) K params ops codec one bits rest rows target dw s)
    (f : Frame (w:=w) (m:=m) K params ops codec one bits ((PacketCallback.body K).proc.result s ∘ bank v)) :
    Header (w:=w) K params ops codec one bits rest rows target dw ((increment v).proc.result ((PacketCallback.body K).proc.result s)) := by
  let b := (PacketCallback.body K).proc.result s
  let c := (increment v).proc.result b
  have hdr : Frame (w:=w) (m:=m) K params ops codec one bits (c ∘ bank v) := by
    rw [show c ∘ bank v=b ∘ bank v from baseStore b]; exact f
  have fix_ (j : Fin 8) (hj : j.val<3) : c (fixedPort v j)=s (fixedPort v j) :=
    (constant b j hj).trans ((PacketCallback.body K).frame _ (fixedFree K j) s)
  have more (j : Reg) (d : j∉PacketDigit.program.writes) (g : j∉PacketGate.test.writes) (hj : j∉([0,2,3,17,18]:List Reg)) :
      c (bank v (aux v j))=s (bank v (aux v j)) :=
    (baseSame b _).trans ((PacketCallback.body K).frame _ (preservedAux K j d g hj) s)
  exact ⟨hdr,(fix_ 0 (by decide)).trans h.rowsWord,(fix_ 1 (by decide)).trans h.targetWord,
    (congrArg List.length (fix_ 2 (by decide))).trans h.count,(congrArg List.length (more 1 (by decide) (by decide) (by decide))).trans h.width,
    (congrArg List.length (more 4 (by decide) (by decide) (by decide))).trans h.cap⟩

end Ssc.D1.PacketCounter


