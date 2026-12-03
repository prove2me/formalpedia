-- Prove2me | solution 1 for RollingProbeQN.Convex.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:08:01.757728+00:00
-- url     : https://prove2.me/submissions/554f7e17-9218-431e-b332-a74ea22c3d3c

import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Definitions.hex_96.hex_2f.Def_RollingProbeQN_Convex_IsAHPERun

set_option autoImplicit false

namespace RollingProbeQN.Convex

private lemma sqrt_mass_step {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) :
    Real.sqrt a + Real.sqrt l / 2 ≤ Real.sqrt (a + aOf a l) := by
  have hd : 2 * Real.sqrt l * Real.sqrt a ≤ Real.sqrt (l ^ 2 + 4 * l * a) := by
    apply Real.le_sqrt_of_sq_le
    calc
      (2 * Real.sqrt l * Real.sqrt a) ^ 2 =
          4 * (Real.sqrt l) ^ 2 * (Real.sqrt a) ^ 2 := by ring
      _ = 4 * l * a := by rw [Real.sq_sqrt hl, Real.sq_sqrt ha]
      _ ≤ l ^ 2 + 4 * l * a := by nlinarith [sq_nonneg l]
  apply Real.le_sqrt_of_sq_le
  unfold aOf
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hl]

end RollingProbeQN.Convex

open RollingProbeQN.Convex

theorem solution {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {σ R : ℝ} {N : ℕ}
    {lam : ℕ → ℝ} {x y z : ℕ → EuclideanSpace ℝ (Fin d)} {A : ℕ → ℝ}
    {xstar : EuclideanSpace ℝ (Fin d)}
    (hconv : ConvexOn ℝ Set.univ F) (hdiff : Differentiable ℝ F)
    (hmin : IsMinOn F Set.univ xstar) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hR : ‖x 0 - xstar‖ ≤ R) (hrun : IsAHPERun F σ N lam x y z A) :
    1 / 2 * ∑ k ∈ Finset.range N, Real.sqrt (lam k) ≤ Real.sqrt (A N) ∧
      1 / 4 * (∑ k ∈ Finset.range N, Real.sqrt (lam k)) ^ 2 ≤ A N := by
  have hmain : ∀ n : ℕ, n ≤ N →
      0 ≤ A n ∧
        1 / 2 * ∑ k ∈ Finset.range n, Real.sqrt (lam k) ≤ Real.sqrt (A n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      constructor
      · simpa only [hrun.1] using (le_refl (0 : ℝ))
      · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
        exact Real.sqrt_nonneg _
    | succ n ih =>
      intro hn
      have hnN : n < N := Nat.lt_of_succ_le hn
      obtain ⟨ha, hs⟩ := ih (Nat.le_of_lt hnN)
      have hl : 0 < lam n := (hrun.2.2 n hnN).1
      have hrec : A (n + 1) = A n + aOf (A n) (lam n) :=
        (hrun.2.2 n hnN).2.1
      have hinc : 0 ≤ aOf (A n) (lam n) := by
        unfold aOf
        positivity
      have hnext : 0 ≤ A (n + 1) := by
        rw [hrec]
        exact add_nonneg ha hinc
      have hstep : Real.sqrt (A n) + Real.sqrt (lam n) / 2 ≤ Real.sqrt (A (n + 1)) := by
        rw [hrec]
        exact sqrt_mass_step ha (le_of_lt hl)
      constructor
      · exact hnext
      · rw [Finset.sum_range_succ]
        linarith
  obtain ⟨ha, hs⟩ := hmain N le_rfl
  refine ⟨hs, ?_⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, Real.sqrt (lam k) :=
    Finset.sum_nonneg (fun k hk => Real.sqrt_nonneg (lam k))
  have hprod : 0 ≤
      (Real.sqrt (A N) - 1 / 2 * ∑ k ∈ Finset.range N, Real.sqrt (lam k)) *
      (Real.sqrt (A N) + 1 / 2 * ∑ k ∈ Finset.range N, Real.sqrt (lam k)) := by
    apply mul_nonneg
    · exact sub_nonneg.mpr hs
    · exact add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) hsum)
  nlinarith [Real.sq_sqrt ha]
