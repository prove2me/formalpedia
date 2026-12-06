-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T23:13:26.688553+00:00
-- url     : https://prove2.me/submissions/2aa3c709-847d-4253-890e-c255acffa8fe

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

/-- Binomial inversion (the mass identity of B2-W1, hypothesis-free part):
the Hausdorff weights of any sequence sum to its initial value. Adapted
from the B2-W1 proof (fiberwise double-sum evaluation). -/
theorem mass_identity (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))
      = a 0 := by
  set F : ℕ → ℕ → ℝ := fun k i =>
    (n.choose k : ℝ) * ((-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i)) with hF
  have key : ∀ j : ℕ, ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)
      = (0 : ℝ) ^ j := by
    intro j
    have h := add_pow (-1 : ℝ) 1 j
    rw [neg_add_cancel] at h
    have h2 : (0 : ℝ) ^ j = ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * (-1 : ℝ) ^ m := by
      rw [h]
      apply Finset.sum_congr rfl
      intro m _
      rw [one_pow]; ring
    have hrefl : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)
        = ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ k := by
      rw [← Finset.sum_range_reflect (fun k => (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)) (j + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      show (j.choose (j + 1 - 1 - k) : ℝ) * (-1 : ℝ) ^ (j - (j + 1 - 1 - k)) = _
      rw [show j + 1 - 1 - k = j - k by omega, Nat.sub_sub_self hkj, Nat.choose_symm hkj]
    rw [hrefl, h2]
  have step1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))
      = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1), F k i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
  rw [step1]
  have step2 : ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1), F k i
      = ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p.1 p.2 := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hsub : Finset.range (n - k + 1) ⊆ Finset.range (n + 1) := by
      intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    apply Finset.sum_subset hsub
    intro i hi hi'
    have hi1 : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi2 : n - k < i := by
      by_contra hcon
      push_neg at hcon
      exact hi' (Finset.mem_range.2 (by omega))
    have : (n - k).choose i = 0 := Nat.choose_eq_zero_of_lt hi2
    simp [hF, this]
  rw [step2]
  have step3 : ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p.1 p.2
      = ∑ j ∈ Finset.range (2 * n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_range]
    omega
  rw [step3]
  have step4 : ∑ j ∈ Finset.range (2 * n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2
      = ∑ j ∈ Finset.range (n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2 := by
    have hsub : Finset.range (n + 1) ⊆ Finset.range (2 * n + 1) := by
      intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    refine (Finset.sum_subset hsub ?_).symm
    intro j hj hj'
    have hj1 : j ≤ 2 * n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hj2 : n < j := by
      by_contra hcon
      push_neg at hcon
      exact hj' (Finset.mem_range.2 (by omega))
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hk1, hi1⟩, hsum⟩ := hp
    have hkn : p.1 ≤ n := Nat.lt_succ_iff.1 hk1
    have hgt : n - p.1 < p.2 := by omega
    have : (n - p.1).choose p.2 = 0 := Nat.choose_eq_zero_of_lt hgt
    simp [hF, this]
  rw [step4]
  have step5 : ∀ j ∈ Finset.range (n + 1),
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2
      = ∑ k ∈ Finset.range (j + 1), F k (j - k) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hset : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun p => p.1 + p.2 = j) = Finset.HasAntidiagonal.antidiagonal j := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · intro h
        exact h.2
      · intro h
        refine ⟨⟨?_, ?_⟩, h⟩ <;> omega
    rw [hset]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k i => F k i) j
  rw [Finset.sum_congr rfl step5]
  have step6 : ∀ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (j + 1), F k (j - k) = a j * (n.choose j : ℝ) * (0 : ℝ) ^ j := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hterm : ∀ k ∈ Finset.range (j + 1),
        F k (j - k) = (a j * (n.choose j : ℝ)) * ((j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hcm : (n.choose k) * ((n - k).choose (j - k)) = (n.choose j) * (j.choose k) :=
        (Nat.choose_mul (n := n) (k := j) (s := k) hkj).symm
      have hsum : k + (j - k) = j := Nat.add_sub_cancel' hkj
      simp only [hF]
      rw [hsum]
      have hcast : ((n.choose k : ℝ) * ((n - k).choose (j - k) : ℝ)) = ((n.choose j : ℝ) * (j.choose k : ℝ)) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, hcm]
      calc (n.choose k : ℝ) * ((-1 : ℝ) ^ (j - k) * ((n - k).choose (j - k) : ℝ) * a j)
          = ((n.choose k : ℝ) * ((n - k).choose (j - k) : ℝ)) * ((-1 : ℝ) ^ (j - k) * a j) := by ring
        _ = ((n.choose j : ℝ) * (j.choose k : ℝ)) * ((-1 : ℝ) ^ (j - k) * a j) := by rw [hcast]
        _ = (a j * (n.choose j : ℝ)) * ((j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, key]
  rw [Finset.sum_congr rfl step6]
  have hsingle : ∑ j ∈ Finset.range (n + 1), a j * (n.choose j : ℝ) * (0 : ℝ) ^ j
      = a 0 * (n.choose 0 : ℝ) * (0 : ℝ) ^ 0 := by
    apply Finset.sum_eq_single 0
    · intro j _ hj0
      rw [zero_pow (Nat.pos_of_ne_zero hj0).ne']
      ring
    · simp
  rw [hsingle]
  simp

end Kyprianou.Ch09

theorem solution :
    ∀ (f : ℝ → ℝ) (x : ℝ) (m : ℕ), 1 ≤ m →
      ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
        (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
          f (x + (k : ℝ) + (i : ℝ)))) * ((k : ℝ) / m)
      = f (x + 1) := by
  intro f x m hm
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M + 1 := ⟨m - 1, by omega⟩
  -- the shifted sequence b j = f (x + j + 1), whose mass identity at M is the goal
  set b : ℕ → ℝ := fun j => f (x + (j : ℝ) + 1) with hb
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  -- coefficient identity: ((M+1).choose (J+1)) * ((J+1)/(M+1)) = M.choose J
  have hfac : ∀ J : ℕ, ((M + 1).choose (J + 1) : ℝ) * (((J : ℝ) + 1) / ((M : ℝ) + 1))
      = (M.choose J : ℝ) := by
    intro J
    have h := Nat.add_one_mul_choose_eq (n := M) (k := J)
    have h' : ((M : ℝ) + 1) * (M.choose J : ℝ)
        = ((M + 1).choose (J + 1) : ℝ) * ((J : ℝ) + 1) := by exact_mod_cast h
    rw [mul_div_assoc', div_eq_iff hM]
    rw [mul_comm ((M.choose J : ℝ)) ((M : ℝ) + 1)]
    exact h'.symm
  -- per-term identity: the (J+1)-st summand equals the J-th mass-identity summand of b
  have hterm : ∀ J ∈ Finset.range (M + 1),
      ((M + 1).choose (J + 1) : ℝ) *
        (∑ i ∈ Finset.range (M + 1 - (J + 1) + 1), (-1 : ℝ) ^ i *
          ((M + 1 - (J + 1)).choose i : ℝ) * f (x + ((J + 1 : ℕ) : ℝ) + (i : ℝ))) *
          (((J + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))
      = (M.choose J : ℝ) *
        (∑ i ∈ Finset.range (M - J + 1), (-1 : ℝ) ^ i * ((M - J).choose i : ℝ) * b (J + i)) := by
    intro J _hJ
    have hidx : M + 1 - (J + 1) = M - J := by omega
    have hsum : (∑ i ∈ Finset.range (M + 1 - (J + 1) + 1), (-1 : ℝ) ^ i *
          ((M + 1 - (J + 1)).choose i : ℝ) * f (x + ((J + 1 : ℕ) : ℝ) + (i : ℝ)))
        = ∑ i ∈ Finset.range (M - J + 1), (-1 : ℝ) ^ i * ((M - J).choose i : ℝ) * b (J + i) := by
      rw [hidx]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [hb]
      show (-1 : ℝ) ^ i * ((M - J).choose i : ℝ) * f (x + ((J + 1 : ℕ) : ℝ) + (i : ℝ))
        = (-1 : ℝ) ^ i * ((M - J).choose i : ℝ) * f (x + ((J + i : ℕ) : ℝ) + 1)
      congr 1
      congr 1
      push_cast
      ring
    rw [hsum]
    have hcast : ((J + 1 : ℕ) : ℝ) = (J : ℝ) + 1 := by push_cast; ring
    have hcastM : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    rw [hcast, hcastM]
    set S : ℝ := ∑ i ∈ Finset.range (M - J + 1), (-1 : ℝ) ^ i *
      ((M - J).choose i : ℝ) * b (J + i) with hS
    linear_combination S * hfac J
  -- peel off the k = 0 summand (it vanishes: factor (0 : ℝ) / (M + 1) = 0)
  rw [Finset.sum_range_succ']
  have h0 : ((M + 1).choose 0 : ℝ) *
      (∑ i ∈ Finset.range (M + 1 - 0 + 1), (-1 : ℝ) ^ i * ((M + 1 - 0).choose i : ℝ) *
        f (x + ((0 : ℕ) : ℝ) + (i : ℝ))) * (((0 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) = 0 := by
    simp
  rw [h0, add_zero]
  rw [Finset.sum_congr rfl hterm]
  have hmass := Kyprianou.Ch09.mass_identity b M
  rw [hmass]
  rw [hb]
  simp
