-- Prove2me | Definitions.hex_9d.hex_66.Def_MOP_IteratedSubdivision
-- name    : MOP_IteratedSubdivision
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:07:20.556632+00:00
-- url     : https://prove2.me/theorems/9d668e47-7f6c-5dcd-90d1-90f14ae4caa3
-- title:
--   Barycentric subdivision of a finite complex by face chains and its iteration
-- statement:
--   Original faces are encoded in binary, and barycentric subdivision is defined by taking inclusion chains of nonempty faces as the new faces. A complex with no faces remains faceless, and the operation is iterated a natural number of times together with the changing finite number of labels.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 . Section 2.1 conventions and barycentric subdivision in Section 8 and the paragraph following Question 10.5. The bit encoding and dependent pair are the finite representation of the standard nonempty-face-chain construction, preserving the distinction between the void and empty complexes.

import Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion
import Mathlib.Data.Nat.Bitwise

noncomputable section

namespace MindUploadOpen.IteratedSubdivision

open MindUploadOpen.ConvexCodes

def decodeFace (n : ℕ) (v : Fin (2 ^ n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v.val.testBit i.val = true)

def barycentric {n : ℕ} (K : Code n) : Code (2 ^ n) :=
  {s | K.Nonempty ∧
    (∀ v ∈ s, (decodeFace n v).Nonempty ∧ decodeFace n v ∈ K) ∧
    (∀ v ∈ s, ∀ w ∈ s,
      decodeFace n v ⊆ decodeFace n w ∨ decodeFace n w ⊆ decodeFace n v)}

def iterateSubdivision : ℕ → (Σ n : ℕ, Code n) → (Σ n : ℕ, Code n)
  | 0, K => K
  | r + 1, K => iterateSubdivision r ⟨2 ^ K.1, barycentric K.2⟩

end MindUploadOpen.IteratedSubdivision


