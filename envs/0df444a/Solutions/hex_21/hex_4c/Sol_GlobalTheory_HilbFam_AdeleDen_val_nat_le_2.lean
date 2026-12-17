-- Prove2me | solution 2 for GlobalTheory.HilbFam.AdeleDen.val_nat_le
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:39:19.336906+00:00
-- url     : https://prove2.me/submissions/62596987-48c2-4f11-a8fe-b3bff411a408

import Mathlib
set_option maxHeartbeats 400000

open NumberField UpperHalfPlane
open scoped Classical MatrixGroups nonZeroDivisors
open IsDedekindDomain

theorem solution {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    Valued.v ((n : w.adicCompletion E)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

