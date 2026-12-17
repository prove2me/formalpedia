-- Prove2me | solution 1 for Sublemma.MO.mo_112419
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:30:15.625555+00:00
-- url     : https://prove2.me/submissions/8e6efed6-60f0-4770-be74-d46fac92ed3e

import Mathlib

set_option autoImplicit false


namespace OMA.P112419

open ArithmeticFunction in
theorem lambert (x : ℝ) (hx : |x| < 1) :
    ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2 := by
  have hr : ‖x‖ < 1 := by simpa using hx
  let F : ℕ+ × ℕ+ → ℝ := fun p => (Nat.totient (p.1 : ℕ) : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))
  have hS : Summable F := by
    have h1 := (summable_prod_mul_pow 1 hr).prod_symm
    have h2 : Summable fun p : ℕ+ × ℕ+ => ((p.1 : ℕ) : ℝ) ^ 1 * x ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
      refine h1.congr ?_
      intro p
      simp [mul_comm]
    refine Summable.of_norm_bounded h2.abs ?_
    intro p
    have h3 : (Nat.totient (p.1 : ℕ) : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le _
    calc ‖F p‖ = (Nat.totient (p.1 : ℕ) : ℝ) * |x ^ ((p.1 : ℕ) * (p.2 : ℕ))| := by
          simp [F, abs_mul]
      _ ≤ ((p.1 : ℕ) : ℝ) * |x ^ ((p.1 : ℕ) * (p.2 : ℕ))| :=
          mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ = |((p.1 : ℕ) : ℝ) ^ 1 * x ^ ((p.1 : ℕ) * (p.2 : ℕ))| := by
          simp [abs_mul]
  -- left side as iterated sum
  have hL : ∀ d : ℕ+, ∑' c : ℕ+, F (d, c) =
      (Nat.totient d : ℝ) * x ^ (d : ℕ) / (1 - x ^ (d : ℕ)) := by
    intro d
    have hd : ‖x ^ (d : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr (NeZero.ne _)
    have hg := tsum_geometric_of_norm_lt_one hd
    have hne : 1 - x ^ (d : ℕ) ≠ 0 := by
      intro h
      have : x ^ (d : ℕ) = 1 := by linarith
      rw [this] at hd; simp at hd
    have hs : ∑' c : ℕ+, (x ^ (d : ℕ)) ^ (c : ℕ) = x ^ (d : ℕ) / (1 - x ^ (d : ℕ)) := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n => (x ^ (d : ℕ)) ^ n)]
      simp_rw [pow_succ, tsum_mul_right, hg]
      field_simp
    calc ∑' c : ℕ+, F (d, c) = ∑' c : ℕ+, (Nat.totient d : ℝ) * (x ^ (d : ℕ)) ^ (c : ℕ) := by
          refine tsum_congr fun c => ?_
          simp [F, pow_mul]
      _ = _ := by rw [tsum_mul_left, hs]; ring
  have hS' : Summable (F ∘ sigmaAntidiagonalEquivProd) :=
    (sigmaAntidiagonalEquivProd.summable_iff).2 hS
  have hn : ∀ n : ℕ+, ∑' c : Nat.divisorsAntidiagonal (n : ℕ),
      F (sigmaAntidiagonalEquivProd ⟨n, c⟩) = ((n : ℕ) : ℝ) * x ^ (n : ℕ) := by
    intro n
    have hc : ∀ c : Nat.divisorsAntidiagonal (n : ℕ), F (sigmaAntidiagonalEquivProd ⟨n, c⟩) =
        (Nat.totient c.1.1 : ℝ) * x ^ (n : ℕ) := by
      intro c
      have := Nat.mem_divisorsAntidiagonal.mp c.2
      simp [F, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, this.1]
    simp_rw [hc]
    rw [tsum_fintype, ← Finset.sum_mul]
    congr 1
    rw [Finset.univ_eq_attach, Finset.sum_attach (Nat.divisorsAntidiagonal (n : ℕ))
      (fun p => (Nat.totient p.1 : ℝ))]
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => (Nat.totient a : ℝ))]
    rw [← Nat.cast_sum, Nat.sum_totient]
  have hR : ∑' p, F p = ∑' e : ℕ+, ((e : ℕ) : ℝ) * x ^ (e : ℕ) := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq F]
    refine (hS'.tsum_sigma).trans ?_
    exact tsum_congr hn
  have hT : ∑' e : ℕ+, ((e : ℕ) : ℝ) * x ^ (e : ℕ) = x / (1 - x) ^ 2 := by
    have hs : Summable fun n : ℕ => (n : ℝ) * x ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℝ) * x ^ n)]
    have := hs.tsum_eq_zero_add
    rw [tsum_coe_mul_geometric_of_norm_lt_one hr] at this
    simp at this
    simpa using this.symm
  have hlhs : ∑' d : ℕ+, (Nat.totient d : ℝ) * x ^ (d : ℕ) / (1 - x ^ (d : ℕ)) = ∑' p, F p := by
    rw [hS.tsum_prod]
    exact (tsum_congr fun d => (hL d).symm)
  rw [hlhs, hR, hT]

end OMA.P112419

theorem solution :
    (∀ x : ℝ, |x| < 1 →
      ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2) ∧
    ∑' n : ℕ+, (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1) = 2 := by
  refine ⟨fun x hx => OMA.P112419.lambert x hx, ?_⟩
  have h := OMA.P112419.lambert (1/2) (by norm_num [abs_of_pos])
  have e : ∀ n : ℕ+, (Nat.totient n : ℝ) * (1/2 : ℝ) ^ (n : ℕ) / (1 - (1/2 : ℝ) ^ (n : ℕ)) =
      (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1) := by
    intro n
    have h2 : (1 : ℝ) < 2 ^ (n : ℕ) := one_lt_pow₀ (by norm_num) (NeZero.ne _)
    have h3 : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
    have h4 : (2 : ℝ) ^ (n : ℕ) ≠ 0 := by positivity
    rw [one_div, inv_pow]
    field_simp
  simp_rw [e] at h
  rw [h]; norm_num
