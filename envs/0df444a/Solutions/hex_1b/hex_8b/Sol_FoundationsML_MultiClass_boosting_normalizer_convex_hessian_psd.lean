-- Prove2me | solution 1 for FoundationsML.MultiClass.boosting_normalizer_convex_hessian_psd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:56:02.13332+00:00
-- url     : https://prove2.me/submissions/dcfc5dc2-f582-4651-bbcc-3bb097dd9a76

import Mathlib

open Finset in
theorem solution (m N : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (u : Fin m → Fin N → ℝ) :
    ConvexOn ℝ Set.univ (fun a : Fin N → ℝ => ∑ i, w i * Real.exp (∑ j, a j * u i j)) ∧
    ∀ a x : Fin N → ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ∑ i, w i * Real.exp (∑ j, (a + s • x) j * u i j))
        (∑ i, w i * Real.exp (∑ j, (a + t • x) j * u i j) * ∑ j, x j * u i j) t ∧
      HasDerivAt (fun s : ℝ => ∑ i, w i * Real.exp (∑ j, (a + s • x) j * u i j) *
          ∑ j, x j * u i j)
        (∑ i, w i * Real.exp (∑ j, (a + t • x) j * u i j) * (∑ j, x j * u i j) ^ 2) t ∧
      0 ≤ ∑ i, w i * Real.exp (∑ j, (a + t • x) j * u i j) * (∑ j, x j * u i j) ^ 2 := by
  refine ⟨⟨convex_univ, fun a _ b _ θ η hθ hη hθη => ?_⟩, fun a x t => ?_⟩
  · simp only [smul_eq_mul, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hlin : ∑ j, (θ • a + η • b) j * u i j =
        θ * ∑ j, a j * u i j + η * ∑ j, b j * u i j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_; ring
    rw [hlin]
    have hc := convexOn_exp.2 (Set.mem_univ (∑ j, a j * u i j))
      (Set.mem_univ (∑ j, b j * u i j)) hθ hη hθη
    simp only [smul_eq_mul] at hc
    have := mul_le_mul_of_nonneg_left hc (hw i)
    linarith
  · have hin : ∀ i s, HasDerivAt (fun s : ℝ => ∑ j, (a + s • x) j * u i j)
        (∑ j, x j * u i j) s := by
      intro i s
      have : (fun s : ℝ => ∑ j, (a + s • x) j * u i j) =
          fun s => ∑ j, a j * u i j + s * ∑ j, x j * u i j := by
        funext s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_; ring
      rw [this]
      have := ((hasDerivAt_id s).mul_const (∑ j, x j * u i j)).const_add (∑ j, a j * u i j)
      simpa using this
    have hE : ∀ i s, HasDerivAt (fun s : ℝ => w i * Real.exp (∑ j, (a + s • x) j * u i j))
        (w i * Real.exp (∑ j, (a + s • x) j * u i j) * ∑ j, x j * u i j) s := by
      intro i s
      have := ((hin i s).exp).const_mul (w i)
      exact this.congr_deriv (by ring)
    refine ⟨?_, ?_, ?_⟩
    · exact HasDerivAt.fun_sum (fun i _ => hE i t)
    · refine HasDerivAt.fun_sum (fun i _ => ?_)
      have := (hE i t).mul_const (∑ j, x j * u i j)
      exact this.congr_deriv (by ring)
    · exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i) (Real.exp_pos _).le) (sq_nonneg _)
