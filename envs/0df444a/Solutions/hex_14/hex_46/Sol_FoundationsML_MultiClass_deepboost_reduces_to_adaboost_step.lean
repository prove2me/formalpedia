-- Prove2me | solution 1 for FoundationsML.MultiClass.deepboost_reduces_to_adaboost_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:36:30.963125+00:00
-- url     : https://prove2.me/submissions/adadde6b-4315-4fab-95e8-aa3467f71887

import Mathlib
import Theorems.hex_3f.hex_ad.Thm_FoundationsML_MultiClass_deepboost_l1_exp_step_three_cases

open FoundationsML.MultiClass

open Finset in
theorem solution {X : Type*} {m N : ℕ} (hm : 0 < m)
    (x : Fin m → X) (y : Fin m → ℝ) (h : Fin N → X → ℝ) (Λ : Fin N → ℝ)
    (α : Fin N → ℝ) (k : Fin N) (hΛ : Λ k = 0)
    (hpm : ∀ i, y i * h k (x i) = 1 ∨ y i * h k (x i) = -1) :
    let f : (Fin N → ℝ) → Fin m → ℝ := fun α i => ∑ j, α j * h j (x i)
    let F : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i, Real.exp (1 - y i * f α i)) +
      ∑ j, Λ j * |α j|
    let S : ℝ := ∑ i, Real.exp (1 - y i * f α i)
    let D : Fin m → ℝ := fun i => Real.exp (1 - y i * f α i) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, D i * (y i * h k (x i)))
    0 < ε → ε < 1 →
    ∀ η' : ℝ, F (α + ((1 / 2) * Real.log ((1 - ε) / ε)) • Pi.single k 1) ≤
      F (α + η' • Pi.single k 1) := by
  intro f F S D ε hε0 hε1 η'
  have key := deepboost_l1_exp_step_three_cases hm x y h Λ α k (le_of_eq hΛ.symm) hpm
  dsimp only at key
  have key2 := key hε0 hε1 η'
  have hq : 0 < (1 - ε) / ε := div_pos (by linarith) hε0
  have hlogsqrt : Real.log (Real.sqrt ((1 - ε) / ε)) = (1 / 2) * Real.log ((1 - ε) / ε) := by
    rw [Real.log_sqrt hq.le]; ring
  -- the three-case step equals the AdaBoost step when Λ_k = 0
  have heq : (if |(1 - ε) * Real.exp (α k) - ε * Real.exp (-α k)| ≤ Λ k * m / S then -α k
      else if (1 - ε) * Real.exp (α k) - ε * Real.exp (-α k) > Λ k * m / S then
        Real.log (-(Λ k * m / (2 * ε * S)) + Real.sqrt ((Λ k * m / (2 * ε * S)) ^ 2 + (1 - ε) / ε))
      else Real.log (Λ k * m / (2 * ε * S) + Real.sqrt ((Λ k * m / (2 * ε * S)) ^ 2 + (1 - ε) / ε)))
      = (1 / 2) * Real.log ((1 - ε) / ε) := by
    simp only [hΛ, zero_mul, zero_div, neg_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    split_ifs with h1 h2
    · -- E = 0
      have hE : (1 - ε) * Real.exp (α k) = ε * Real.exp (-α k) := by
        have := abs_nonpos_iff.1 h1; linarith
      have h2a : Real.exp (2 * α k) = ε / (1 - ε) := by
        have hpos : 0 < 1 - ε := by linarith
        have : Real.exp (2 * α k) = Real.exp (α k) * Real.exp (α k) := by
          rw [← Real.exp_add]; ring_nf
        rw [this, eq_div_iff hpos.ne']
        have hm1 : Real.exp (α k) * Real.exp (-α k) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination (Real.exp (α k)) * hE + ε * hm1
      have : 2 * α k = Real.log (ε / (1 - ε)) := by rw [← h2a, Real.log_exp]
      have hinv : Real.log ((1 - ε) / ε) = -Real.log (ε / (1 - ε)) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv, ← this]; ring
    · exact hlogsqrt
    · exact hlogsqrt
  rw [heq] at key2
  exact key2
