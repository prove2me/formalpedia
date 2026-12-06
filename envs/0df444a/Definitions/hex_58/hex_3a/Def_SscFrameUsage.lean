-- Prove2me | Definitions.hex_58.hex_3a.Def_SscFrameUsage
-- name    : SscFrameUsage
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:42.779509+00:00
-- url     : https://prove2.me/theorems/583a5978-0bdb-5d34-b366-4d40b9384587
-- title:
--   Tape use on a call or return
-- statement:
--   Track the lengths of the saved frame, suspended stack, pending leaf request and final output.

import Definitions.hex_49.hex_8b.Def_SscGridSpace

namespace Ssc.D1.FrameUsage

open WordCode WordFunction WordRecords NodeStore NodeFrame NodeMoves GridSpace

structure NodeFits (R : ℕ) (N : Node) : Prop where
  directory : N.directory.length≤R
  depth : N.depth≤R
  precision : N.precision≤R

def paid (R depth : ℕ) (trail : Word) := trail.length≤depth*(2*FrameCapacity.frame (capacity R)+1)

theorem save {R dep : ℕ} {f : Frame} {trail : Word} (small : (packed f).length≤FrameCapacity.frame (capacity R)) (h : paid R dep trail) :
    paid R (dep+1) (framed (packed f) trail) := by
  unfold paid at *
  rw [DirectoryBudget.frameLength,Nat.succ_mul dep (2*FrameCapacity.frame (capacity R)+1)]
  omega

theorem ordinary {x : Frame} {trail : Word} {R dep top : ℕ} (small : (packed x).length≤FrameCapacity.frame (capacity R))
    (h : paid R dep trail) (height : dep≤top) : (state x trail).length≤FrameCapacity.room (capacity R) top :=
  FrameCapacity.ordinary (capacity R) top x trail small (h.trans (Nat.mul_le_mul_right _ height))

theorem fields {R : ℕ} {N : Node} (base : NodeFits R N) (ph t j : ℕ) (rows pairs total q xs : Word) (g : ℕ) (prod : Word)
    (phase : ph≤64) (shift : t≤R) (pt : j≤R) (r : rows.length≤rowBytes R) (ps : pairs.length≤pairBytes R)
    (acc : total.length≤block R) (wait_ : q.length≤queueBytes R) (digits : xs.length≤2*R+R) (groups : g≤64) (product : prod.length≤block R) :
    (packed (NodeFrame.fields N ph t j rows pairs total q xs g prod)).length≤FrameCapacity.frame (capacity R) := by
  have dir := base.directory; have dep := base.depth; have prec := base.precision
  apply FrameCapacity.framedNode <;> unfold capacity <;> omega

theorem entry {R N} (base : NodeFits R N) : (packed (initial N)).length≤FrameCapacity.frame (capacity R) :=
  fields base 0 0 0 [] [] [] [] [] 0 [] (by decide) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by decide) (Nat.zero_le _)

theorem leaf {R dep top N trail} (small : NodeFits R N) (h : paid R dep trail) (height : dep≤top) :
    (NodeMoves.pending N.directory N.precision trail).length≤FrameCapacity.room (capacity R) top :=
  FrameCapacity.leaf (capacity R) top N.precision N.directory trail (small.directory.trans (by unfold capacity; omega)) (small.precision.trans (by unfold capacity; omega))
    (h.trans (Nat.mul_le_mul_right _ height))

theorem answer {R dep top} {w trail : Word} (small : w.length≤block R) (h : paid R dep trail) (height : dep≤top) :
    (ReturnStack.state 2 w trail).length≤FrameCapacity.room (capacity R) top :=
  FrameCapacity.answer (capacity R) top w trail (small.trans (by unfold capacity; omega)) (h.trans (Nat.mul_le_mul_right _ height))

theorem terminal {R top} (w : Word) (small : w.length≤block R) :
    (ReturnStack.state 3 w []).length≤FrameCapacity.room (capacity R) top := by
  simp only [ReturnStack.state,DirectoryBudget.frameLength,lengthNat,List.length_nil]
  unfold FrameCapacity.room FrameCapacity.frame capacity
  omega

end Ssc.D1.FrameUsage


