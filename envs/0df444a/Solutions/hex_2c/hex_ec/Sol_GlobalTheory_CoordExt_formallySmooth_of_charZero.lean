-- Prove2me | solution 1 for GlobalTheory.CoordExt.formallySmooth_of_charZero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:55:20.774466+00:00
-- url     : https://prove2.me/submissions/9b6b9e07-3961-49c9-9011-30b913f2d637

import Mathlib

theorem solution (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] :
    Algebra.FormallySmooth F K := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F K
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range x)) K := by
    have := hx.isAlgebraic_field
    convert this using 2
    <;> simp
  have : Algebra.IsSeparable (IntermediateField.adjoin F (Set.range x)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1
