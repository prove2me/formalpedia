-- Prove2me | Definitions.hex_06.hex_13.Def_SscFrameCapacity
-- name    : SscFrameCapacity
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:16.399364+00:00
-- url     : https://prove2.me/theorems/06136e92-efc0-514a-ba43-65c557539158
-- title:
--   Bounds on stack frames
-- statement:
--   Count the bits in node frames, suspended continuations, leaf requests and answers.

import Definitions.hex_7b.hex_cf.Def_SscDirectoryBudget
import Definitions.hex_0f.hex_ae.Def_SscNodeFrame
import Definitions.hex_90.hex_ec.Def_SscNodeMoves

namespace Ssc.D1.FrameCapacity

open WordCode WordFunction WordRecords NodeStore NodeFrame WordCode.Resources

def frame (b : ℕ) := 13*(2*b+1)
def room (b depth : ℕ) := 10+4*(frame b+b+1)+depth*(2*frame b+1)

theorem framedNode (b : ℕ) (N : Node) (ph t j : ℕ) (rows pairs total q xs : Word) (g : ℕ) (prod : Word)
    (h0 : ph≤b) (h1 : N.directory.length≤b) (h2 : N.depth≤b) (h3 : N.precision≤b)
    (h4 : t≤b) (h5 : j≤b) (h6 : rows.length≤b) (h7 : pairs.length≤b) (h8 : total.length≤b)
    (h9 : q.length≤b) (h10 : xs.length≤b) (h11 : g≤b) (h12 : prod.length≤b) :
    (packed (fields N ph t j rows pairs total q xs g prod)).length≤frame b := by
  apply DirectoryBudget.array
  intro i
  fin_cases i
  · exact (lengthNat ph).le.trans h0
  · exact h1
  · exact (lengthNat N.depth).le.trans h2
  · exact (lengthNat N.precision).le.trans h3
  · exact (lengthNat t).le.trans h4
  · exact (lengthNat j).le.trans h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact (lengthNat g).le.trans h11
  · exact h12

theorem stack (b depth : ℕ) (saved : List Word) (n : saved.length≤depth) (h : ∀s∈saved,s.length≤frame b) :
    (ReturnStack.stack saved).length≤depth*(2*frame b+1) :=
  (ReturnStack.fits saved _ h).trans (Nat.mul_le_mul_right _ n)

theorem ordinary (b dep : ℕ) (s : Frame) (ts : Word) (f : (packed s).length≤frame b)
    (h : ts.length≤dep*(2*frame b+1)) : (NodeMoves.state s ts).length≤room b dep := by
  simp only [NodeMoves.state,ReturnStack.state,DirectoryBudget.frameLength,lengthNat,room]
  omega

theorem leaf (b dep p : ℕ) (dir ts : Word) (g : dir.length≤b) (hp : p≤b)
    (h : ts.length≤dep*(2*frame b+1)) : (NodeMoves.pending dir p ts).length≤room b dep := by
  simp only [NodeMoves.pending,ReturnStack.state,DirectoryBudget.frameLength,lengthNat,room]
  unfold frame at *
  omega

theorem answer (b dep : ℕ) (value trail : Word) (hv : value.length≤b)
    (ht : trail.length≤dep*(2*frame b+1)) : (ReturnStack.state 2 value trail).length≤room b dep := by
  simp only [ReturnStack.state,DirectoryBudget.frameLength,lengthNat,room]
  omega

theorem space (e : ℕ) : ∃D,∀ n≥2,∀ b≤n^e,∀ dep≤n^e,room b dep≤n^D := by
  let x := StackCode.Workflow.Bracket.powerOf Bound.size e
  let f := Bound.mul (.const 13) (.add (.mul (.const 2) x) (.const 1))
  let bound := Bound.add (.add (.const 10) (.mul (.const 4) (.add (.add f x) (.const 1)))) (.mul x (.add (.mul (.const 2) f) (.const 1)))
  obtain ⟨D,cap⟩ := bound.power
  refine ⟨D,?_⟩
  intro n large b hb dep hd
  have fb : frame b≤frame (n^e) := by unfold frame; omega
  have room_ : room b dep≤room (n^e) (n^e) := by
    unfold room
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hd (by omega))
  exact room_.trans (by simpa only [room,frame,bound,f,x,Resources.Bound.eval,StackCode.Workflow.Bracket.powerOfEval] using cap n large)

end Ssc.D1.FrameCapacity


