-- Prove2me | solution 1 for FoundationsML.MultiClass.svmstruct_margin_rescaling_squared_step_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:30:11.976751+00:00
-- url     : https://prove2.me/submissions/c93564b6-05a5-459a-be28-c6f9279c4ac7

import Mathlib

open Finset

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (α : I → ℝ) (r₀ : I) (ε R : ℝ) (hε : 0 < ε) (hR : ‖v r₀‖ ≤ R) :
    let K : I → I → ℝ := fun r q =>
      inner ℝ (v r) (v q) + if own r = own q then (n : ℝ) / C else 0
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, √(Δ r) * a r - 1 / 2 * ∑ r, ∑ q, a r * a q * K r q
    let w : E := ∑ r, α r • v r
    let ξ : Fin n → ℝ := fun i => ∑ r, if own r = i then (n : ℝ) * α r / C else 0
    ξ (own r₀) + ε < √(Δ r₀) - inner ℝ w (v r₀) →
    ∃ β : ℝ, 0 ≤ β ∧
      ε ^ 2 / (2 * (R ^ 2 + n / C)) ≤ Θ (fun q => α q + if q = r₀ then β else 0) - Θ α := by
  intro K Θ w ξ hstep
  have hK : ∀ r q, K r q = K q r := by
    intro r q; simp only [K]; rw [real_inner_comm]
    by_cases h : own r = own q
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hnC : 0 ≤ (n : ℝ) / C := div_nonneg (Nat.cast_nonneg n) hC.le
  set g := √(Δ r₀) - ∑ q, α q * K r₀ q with hg
  have hsumK : ∑ q, α q * K r₀ q = inner ℝ w (v r₀) + ξ (own r₀) := by
    simp only [K, mul_add, sum_add_distrib, w, ξ, sum_inner, inner_smul_left, conj_trivial]
    congr 1
    · exact sum_congr rfl fun q _ => by rw [real_inner_comm]
    · refine sum_congr rfl fun q _ => ?_
      by_cases h : own r₀ = own q
      · rw [if_pos h, if_pos h.symm]; ring
      · rw [if_neg h, if_neg (Ne.symm h)]; simp
  have hgpos : ε ≤ g := by rw [hg, hsumK]; linarith
  set J := K r₀ r₀ with hJ
  have hJval : J = ‖v r₀‖ ^ 2 + n / C := by
    simp only [hJ, K, if_true, real_inner_self_eq_norm_sq]
  have hgain : ∀ β, Θ (fun q => α q + if q = r₀ then β else 0) - Θ α = β * g - β ^ 2 / 2 * J := by
    intro β
    simp only [Θ]
    have e1 : ∑ r, √(Δ r) * (α r + if r = r₀ then β else 0) = ∑ r, √(Δ r) * α r + β * √(Δ r₀) := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
      ring
    have e2 : ∑ r, ∑ q, (α r + if r = r₀ then β else 0) * (α q + if q = r₀ then β else 0) * K r q =
        ∑ r, ∑ q, α r * α q * K r q + β * ∑ q, α q * K r₀ q + β * ∑ r, α r * K r r₀ + β ^ 2 * J := by
      have : ∀ r q, (α r + if r = r₀ then β else 0) * (α q + if q = r₀ then β else 0) * K r q =
          α r * α q * K r q + (if r = r₀ then β * (α q * K r₀ q) else 0) +
          (if q = r₀ then β * (α r * K r r₀) else 0) +
          (if r = r₀ then (if q = r₀ then β ^ 2 * J else 0) else 0) := by
        intro r q
        by_cases hr : r = r₀ <;> by_cases hq : q = r₀ <;> simp [hr, hq, hJ] <;> ring
      simp_rw [this, sum_add_distrib]
      simp [mul_sum]
    rw [e1, e2]
    have e3 : ∑ r, α r * K r r₀ = ∑ q, α q * K r₀ q := sum_congr rfl fun r _ => by rw [hK]
    rw [e3, hg]; ring
  have hR2 : ‖v r₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Fin.pos (own r₀)
  have hJpos : 0 < J := by rw [hJval]; have := div_pos hnpos hC; positivity
  · refine ⟨g / J, div_nonneg (le_trans hε.le hgpos) hJpos.le, ?_⟩
    rw [hgain]
    have hval : g / J * g - (g / J) ^ 2 / 2 * J = g ^ 2 / (2 * J) := by field_simp; ring
    rw [hval]
    have hg2 : ε ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hε.le hgpos 2
    have hJle : J ≤ R ^ 2 + n / C := by rw [hJval]; linarith
    calc ε ^ 2 / (2 * (R ^ 2 + n / C)) ≤ ε ^ 2 / (2 * J) := by
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ ≤ g ^ 2 / (2 * J) := by gcongr
