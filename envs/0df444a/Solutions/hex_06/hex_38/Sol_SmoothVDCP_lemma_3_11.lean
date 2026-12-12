-- Prove2me | solution 1 for SmoothVDCP.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:52:07.949748+00:00
-- url     : https://prove2.me/submissions/20d543f5-f374-4e36-ae27-637ffe904712

import Mathlib

theorem solution :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ((Nat.divisors N).card : ℝ) ≤ C * (N : ℝ) ^ c := by
  intro c hc
  have hr : (1:ℝ) < (2:ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc
  set r : ℝ := (2:ℝ) ^ c with hrdef
  have hlim : Filter.Tendsto (fun a : ℕ => ((a:ℝ) + 1) / r ^ a) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
    have h2 : Filter.Tendsto (fun a : ℕ => (1:ℝ) / r ^ a) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := r⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hr)
    have := h1.add h2
    simp only [add_zero] at this
    refine this.congr (fun a => ?_)
    simp [add_div]
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  have hM' : ∀ a : ℕ, ((a:ℝ) + 1) ≤ max M 1 * r ^ a := by
    intro a
    have : ((a:ℝ) + 1) / r ^ a ≤ M := hM ⟨a, rfl⟩
    have hp : 0 < r ^ a := by positivity
    rw [div_le_iff₀ hp] at this
    nlinarith [le_max_left M 1, le_max_right M 1, hp]
  set M' := max M 1 with hM'def
  have hM1 : 1 ≤ M' := le_max_right _ _
  refine ⟨M' ^ (⌈(2:ℝ) ^ (1 / c)⌉₊ + 1), fun N hN => ?_⟩
  have hN0 : N ≠ 0 := by omega
  rw [Nat.card_divisors hN0]
  push_cast
  -- pointwise bound
  have key : ∀ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1) ≤
      (if (p:ℝ) ^ c < 2 then M' else 1) * ((p:ℝ) ^ (N.factorization p : ℕ)) ^ c := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    set e := N.factorization p
    have hpe : ((p:ℝ) ^ e) ^ c = ((p:ℝ) ^ c) ^ e := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
    rw [hpe]
    have hpc : r ≤ (p:ℝ) ^ c := Real.rpow_le_rpow (by norm_num) hp2 hc.le
    split_ifs with h
    · calc (e:ℝ) + 1 ≤ M' * r ^ e := hM' e
        _ ≤ M' * ((p:ℝ) ^ c) ^ e := by gcongr
    · push_neg at h
      rw [one_mul]
      calc (e:ℝ) + 1 ≤ 2 ^ e := by
            have := Nat.lt_two_pow_self (n := e)
            exact_mod_cast this
        _ ≤ ((p:ℝ) ^ c) ^ e := by gcongr
  calc (∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1))
      ≤ ∏ p ∈ N.primeFactors, ((if (p:ℝ) ^ c < 2 then M' else 1) * ((p:ℝ) ^ (N.factorization p : ℕ)) ^ c) :=
        Finset.prod_le_prod (fun p _ => by positivity) key
    _ = (∏ p ∈ N.primeFactors, (if (p:ℝ) ^ c < 2 then M' else 1)) * (N:ℝ) ^ c := by
        rw [Finset.prod_mul_distrib]
        congr 1
        have : (N:ℝ) = ∏ p ∈ N.primeFactors, ((p:ℝ) ^ (N.factorization p : ℕ)) := by
          conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hN0]
          rw [Finsupp.prod, Nat.support_factorization]
          push_cast; rfl
        conv_rhs => rw [this]
        rw [← Real.finset_prod_rpow]
        intro p _; positivity
    _ ≤ M' ^ (⌈(2:ℝ) ^ (1 / c)⌉₊ + 1) * (N:ℝ) ^ c := by
        gcongr
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        apply pow_le_pow_right₀ hM1
        calc (N.primeFactors.filter (fun p : ℕ => (p:ℝ) ^ c < 2)).card
            ≤ (Finset.range (⌈(2:ℝ) ^ (1 / c)⌉₊ + 1)).card := by
              apply Finset.card_le_card
              intro p hp
              simp only [Finset.mem_filter] at hp
              simp only [Finset.mem_range]
              have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp.1).two_le
              have : (p:ℝ) < (2:ℝ) ^ (1 / c) := by
                have := Real.rpow_lt_rpow (by positivity) hp.2 (inv_pos.2 hc)
                rw [← Real.rpow_mul (by positivity)] at this
                simpa [one_div, mul_inv_cancel₀ hc.ne'] using this
              have := Nat.le_ceil ((2:ℝ) ^ (1 / c))
              have h3 : (p:ℝ) < ⌈(2:ℝ) ^ (1 / c)⌉₊ := lt_of_lt_of_le ‹(p:ℝ) < _› this
              have : p < ⌈(2:ℝ) ^ (1 / c)⌉₊ := by exact_mod_cast h3
              omega
          _ = _ := Finset.card_range _
