-- Prove2me | Definitions.hex_61.hex_92.Def_MOP_SparseDimensions
-- name    : MOP_SparseDimensions
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:34:42.360311+00:00
-- url     : https://prove2.me/theorems/61921af4-6b2e-588a-89d7-d5e2fc04c57c

import Definitions.hex_4f.hex_34.Def_MOP_ConvexCodes

noncomputable section

namespace MindUploadOpen.SparseDimensions

open MindUploadOpen.ConvexCodes

def ClosedConvexIn (n d : ℕ) (C : Code n) : Prop :=
  ∃ U : Fin n → Set (Space d),
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) ∧ codeOf U = C

def Sparse {n : ℕ} (k : ℕ) (C : Code n) : Prop :=
  ∀ s ∈ C, s.card ≤ k

def IntersectionComplete {n : ℕ} (C : Code n) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∈ C

end MindUploadOpen.SparseDimensions


