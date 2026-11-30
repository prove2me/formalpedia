-- Prove2me | solution 1 for TwoSidedExp.DemandLimit.Supplement.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:05.67308+00:00
-- url     : https://prove2.me/submissions/118852bf-96cb-45ef-aeb4-3e3246611268

import Mathlib
import Definitions.hex_d4.hex_45.Def_TwoSidedExp_DemandLimit_Setting

open Filter Topology MeasureTheory

open TwoSidedExp
open TwoSidedExp.DemandLimit

/-- Lemma 3, p. A5: reindex the finite grid by its natural trial count k = Ny. -/
theorem solution (B : ℝ) (hB : 0 < B) (p : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => sSup {r : ℝ | ∃ k : ℕ, (k : ℝ) ≤ B * N ∧
      r = ∫ x : ℕ, |(x : ℝ) / N - (p : ℝ) * ((k : ℝ) / N)|
        ∂(ProbabilityTheory.binomial k p)}) atTop (𝓝 0) := by
          have hp0 : (0:ℝ) ≤ p := p.2.1
          have hp1 : (p:ℝ) ≤ 1 := p.2.2
          have hsum : ∀ k : ℕ, ∑ j ∈ Finset.Iic k,
              ((k.choose j : ℝ) * (p:ℝ)^j * (1 - (p:ℝ))^(k-j)) = 1 := by
            intro k
            have := congrArg (Polynomial.eval (p:ℝ)) (bernsteinPolynomial.sum ℝ k)
            simpa [bernsteinPolynomial, Polynomial.eval_finsetSum, Nat.range_succ_eq_Iic] using this
          have hvar : ∀ k : ℕ, ∑ j ∈ Finset.Iic k,
              ((k.choose j : ℝ) * (p:ℝ)^j * (1 - (p:ℝ))^(k-j)) * ((j:ℝ) - p * k)^2
                = (k:ℝ) * (p:ℝ) * (1 - (p:ℝ)) := by
            intro k
            have := congrArg (Polynomial.eval (p:ℝ)) (bernsteinPolynomial.variance ℝ k)
            simp [bernsteinPolynomial, Polynomial.eval_finsetSum, Nat.range_succ_eq_Iic] at this
            rw [← this]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          have hkey : ∀ k N : ℕ, ∀ t : ℝ, 0 < t →
              ∫ x : ℕ, |(x : ℝ) / N - (p : ℝ) * ((k : ℝ) / N)| ∂(ProbabilityTheory.binomial k p)
                ≤ (k / (2 * t) + t / 2) / N := by
            intro k N t ht
            rw [ProbabilityTheory.integral_binomial]
            simp only [smul_eq_mul]
            have hterm : ∀ j ∈ Finset.Iic k,
                ((k.choose j : ℝ) * (p:ℝ)^j * (1 - (p:ℝ))^(k-j)) * |(j : ℝ) / N - (p : ℝ) * ((k : ℝ) / N)|
                ≤ (((k.choose j : ℝ) * (p:ℝ)^j * (1 - (p:ℝ))^(k-j)) * ((j:ℝ) - p * k)^2 / (2 * t)
                    + ((k.choose j : ℝ) * (p:ℝ)^j * (1 - (p:ℝ))^(k-j)) * t / 2) / N := by
              intro j _
              have hw : 0 ≤ ((k.choose j : ℝ) * (p:ℝ)^j * (1 - (p:ℝ))^(k-j)) := by
                have : 0 ≤ 1 - (p:ℝ) := by linarith
                positivity
              set w := ((k.choose j : ℝ) * (p:ℝ)^j * (1 - (p:ℝ))^(k-j))
              have h1 : (j : ℝ) / N - (p : ℝ) * ((k : ℝ) / N) = ((j:ℝ) - p * k) / N := by ring
              rw [h1, abs_div, Nat.abs_cast]
              set a := (j:ℝ) - p * k
              have ha : |a| ≤ a^2 / (2*t) + t/2 := by
                rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
                have := sq_abs a
                nlinarith [sq_nonneg (|a| - t)]
              rw [← mul_div_assoc]
              apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
              calc w * |a| ≤ w * (a^2 / (2*t) + t/2) := mul_le_mul_of_nonneg_left ha hw
                _ = _ := by ring
            refine (Finset.sum_le_sum hterm).trans ?_
            rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
              ← Finset.sum_mul, hvar, hsum]
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
            have : (k:ℝ) * p * (1 - p) ≤ k := by
              have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
              have : (p:ℝ) * (1 - p) ≤ 1 := by nlinarith
              nlinarith
            have : (k:ℝ) * p * (1 - p) / (2 * t) ≤ k / (2*t) :=
              div_le_div_of_nonneg_right this (by positivity)
            linarith
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * B / ε^2)
          refine ⟨N0, fun N hN => ?_⟩
          have hNr : (4 * B / ε^2) < (N:ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hN)
          have hNpos : (0:ℝ) < N := lt_trans (by positivity) hNr
          have hbound : ∀ r ∈ {r : ℝ | ∃ k : ℕ, (k : ℝ) ≤ B * N ∧
              r = ∫ x : ℕ, |(x : ℝ) / N - (p : ℝ) * ((k : ℝ) / N)|
                ∂(ProbabilityTheory.binomial k p)}, r ≤ ε / 2 := by
            rintro r ⟨k, hk, rfl⟩
            refine (hkey k N (ε * N / 2) (by positivity)).trans ?_
            rw [div_le_iff₀ hNpos]
            have h4 : 4 * B ≤ ε^2 * N := by
              rw [div_lt_iff₀ (by positivity)] at hNr; linarith
            have : (k:ℝ) / (2 * (ε * N / 2)) ≤ ε * N / 4 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith
            linarith
          have hne : (0:ℝ) ∈ {r : ℝ | ∃ k : ℕ, (k : ℝ) ≤ B * N ∧
              r = ∫ x : ℕ, |(x : ℝ) / N - (p : ℝ) * ((k : ℝ) / N)|
                ∂(ProbabilityTheory.binomial k p)} := by
            refine ⟨0, by simp; positivity, ?_⟩
            simp [ProbabilityTheory.binomial_zero]
          have hup := csSup_le ⟨0, hne⟩ hbound
          have hlo := le_csSup ⟨ε / 2, hbound⟩ hne
          rw [Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith
