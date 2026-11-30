-- Prove2me | solution 1 for NullConeLastCut.signed_cut_bound_of_reflected_regulator
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:16:40.879164+00:00
-- url     : https://prove2.me/submissions/e9a5f9f7-3c0e-4024-88cd-cfc6cb4eff07

import Mathlib
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Finset.Card

open scoped Topology

theorem solution
    {H Cycle : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nonempty Cycle] (X : H →L[ℂ] H)
    (cutState : Finset Cycle → H)
    (regulated : ℕ → Finset Cycle → H)
    (mass : ℕ → ℝ) (B : ℝ)
    (recover : ∀ P : Finset Cycle, P.Nonempty →
      Filter.Tendsto (fun n => regulated n P) Filter.atTop (𝓝 (cutState P)))
    (dominate : ∀ (n : ℕ) (P : Finset Cycle), P.Nonempty →
      ‖regulated n P‖ ^ 2 ≤ mass n)
    (mass_bound : ∀ n, mass n ≤ B) :
    ∀ P : Finset Cycle, P.Nonempty →
      -(‖X‖ * B) ≤ (inner ℂ (cutState P) (X (cutState P))).re  := by
  intro P hP
  have hb : ‖cutState P‖ ^ 2 ≤ B :=
    le_of_tendsto ((recover P hP).norm.pow 2) (Filter.Eventually.of_forall
      (fun n => (dominate n P hP).trans (mass_bound n)))
  have h := norm_inner_le_norm (𝕜 := ℂ) (cutState P) (X (cutState P))
  have hr := Complex.abs_re_le_norm (inner ℂ (cutState P) (X (cutState P)))
  have hX := X.le_opNorm (cutState P)
  calc
    -(‖X‖ * B) ≤ -(‖X‖ * ‖cutState P‖ ^ 2) := neg_le_neg (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    _ = -(‖cutState P‖ * (‖X‖ * ‖cutState P‖)) := by ring
    _ ≤ -(‖cutState P‖ * ‖X (cutState P)‖) := neg_le_neg (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
    _ ≤ -‖inner ℂ (cutState P) (X (cutState P))‖ := neg_le_neg h
    _ ≤ -(abs (inner ℂ (cutState P) (X (cutState P))).re) := neg_le_neg hr
    _ ≤ _ := neg_abs_le _

#print axioms solution
