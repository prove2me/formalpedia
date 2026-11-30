-- Prove2me | solution 1 for KingmanSubadditive.Ulam.theorem_8_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:02.232648+00:00
-- url     : https://prove2.me/submissions/823c27e1-89d8-4a99-afc3-955b7b67a5f2

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField
import Theorems.hex_f7.hex_7b.Thm_KingmanSubadditive_Ulam_avg_lis_eventually_le
import Theorems.hex_db.hex_11.Thm_KingmanSubadditive_Ulam_field_lis_upper
import Theorems.hex_b2.hex_cb.Thm_KingmanSubadditive_Ulam_greedy_field_lower
import Theorems.hex_a1.hex_55.Thm_KingmanSubadditive_Ulam_greedy_kernel_sum_lower

open KingmanSubadditive.Ulam

lemma LBsk_lis_le_n {n : ℕ} (σ : Equiv.Perm (Fin n)) : lis σ ≤ n := by
  unfold lis
  apply Finset.sup_le
  intro s _
  simpa using Finset.card_le_univ s

lemma LBsk_avgLis_nonneg (n : ℕ) : 0 ≤ avgLis n := by
  unfold avgLis; positivity

lemma LBsk_avgLis_le (n : ℕ) : avgLis n ≤ n := by
  unfold avgLis
  rw [div_le_iff₀ (by positivity)]
  calc ∑ σ : Equiv.Perm (Fin n), (lis σ : ℝ) ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) :=
        Finset.sum_le_sum (fun σ _ => by exact_mod_cast LBsk_lis_le_n σ)
    _ = n * (Nat.factorial n : ℝ) := by
        simp [Fintype.card_perm, Fintype.card_fin]; ring

set_option maxHeartbeats 1000000 in
theorem solution (c : ℝ) (hc : ConvergesInProbUniform c) :
    Real.sqrt (8 / Real.pi) ≤ c := by
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hSdef⟩ : ∃ S, S = Real.sqrt (8 / Real.pi) := ⟨_, rfl⟩
  rw [← hSdef] at hlt
  have hS : 0 < S := by rw [hSdef]; apply Real.sqrt_pos.2; positivity
  obtain ⟨g, hgdef⟩ : ∃ g, g = S - c := ⟨_, rfl⟩
  have hg : 0 < g := by rw [hgdef]; linarith
  obtain ⟨n0, hn0⟩ := avg_lis_eventually_le c hc (g / 4) (by positivity)
  have ha : 0 ≤ c + g / 4 := by
    by_contra h
    push Not at h
    have h1 := hn0 (max n0 1) (le_max_left _ _)
    have hpos : 0 < Real.sqrt ((max n0 1 : ℕ) : ℝ) := by
      apply Real.sqrt_pos.2
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n0 1))
    have := LBsk_avgLis_nonneg (max n0 1)
    nlinarith [mul_neg_of_neg_of_pos h hpos]
  have havg : ∀ n : ℕ, avgLis n ≤ (c + g / 4) * Real.sqrt n + n0 := by
    intro n
    by_cases h : n0 ≤ n
    · have := hn0 n h
      have : (0 : ℝ) ≤ n0 := by positivity
      linarith
    · have h1 := LBsk_avgLis_le n
      have h2 : (n : ℝ) ≤ n0 := by exact_mod_cast (by omega : n ≤ n0)
      nlinarith [mul_nonneg ha (Real.sqrt_nonneg (n : ℝ))]
  have hη : 0 < g / (4 * S) := by positivity
  obtain ⟨N0, hN0⟩ := greedy_kernel_sum_lower (g / (4 * S)) hη
  set N : ℕ := N0 + ⌈(4 * (n0 : ℝ) / g) ^ 2⌉₊ + 1 with hNdef
  have hN0le : N0 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hsqN1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hN1
  have hsqN : 4 * (n0 : ℝ) / g < Real.sqrt N := by
    have h1 : (4 * (n0 : ℝ) / g) ^ 2 < N := by
      have := Nat.le_ceil ((4 * (n0 : ℝ) / g) ^ 2)
      have h3 : ((⌈(4 * (n0 : ℝ) / g) ^ 2⌉₊ : ℕ) : ℝ) < N := by
        rw [hNdef]; push_cast; linarith [(Nat.cast_nonneg N0 : (0 : ℝ) ≤ N0)]
      linarith
    have h0 : 0 ≤ 4 * (n0 : ℝ) / g := by positivity
    calc 4 * (n0 : ℝ) / g = Real.sqrt ((4 * (n0 : ℝ) / g) ^ 2) := (Real.sqrt_sq h0).symm
      _ < Real.sqrt N := Real.sqrt_lt_sqrt (by positivity) h1
  obtain ⟨W0, hW0⟩ := hN0 N hN0le
  set W : ℕ := W0 + N + ⌈48 * (N : ℝ) ^ 3 / g⌉₊ + 1 with hWdef
  have hWW0 : W0 ≤ W := by omega
  obtain ⟨B, L, K0, hLB, hlow⟩ := hW0 W hWW0
  have hWpos : (0 : ℝ) < W := by
    have : 0 < W := by omega
    exact_mod_cast this
  have hWN : (N : ℝ) ≤ W := by
    have : N ≤ W := by omega
    exact_mod_cast this
  have hWbig : 48 * (N : ℝ) ^ 3 / g < W := by
    have := Nat.le_ceil (48 * (N : ℝ) ^ 3 / g)
    have h3 : ((⌈48 * (N : ℝ) ^ 3 / g⌉₊ : ℕ) : ℝ) < W := by
      rw [hWdef]; push_cast; linarith [(Nat.cast_nonneg W0 : (0 : ℝ) ≤ W0),
        (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    linarith
  set p : ℝ := (N : ℝ) / (W : ℝ) ^ 2 with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hpdef, div_le_one (by positivity)]
    nlinarith
  have hfield := greedy_field_lower W B L K0 p hp0 hp1 hLB
  have hup := field_lis_upper W p (c + g / 4) n0 hp0 hp1 ha (by positivity) havg
  have hpW : p * (W : ℝ) ^ 2 = N := by rw [hpdef]; field_simp
  rw [hpW] at hup
  have herr1 : 8 * p ^ 2 * (W : ℝ) ^ 3 = 8 * (N : ℝ) ^ 2 / W := by
    rw [hpdef]; field_simp
  have herr2 : 4 * p ^ 3 * (W : ℝ) ^ 5 = 4 * (N : ℝ) ^ 3 / W := by
    rw [hpdef]; field_simp
  rw [herr1, herr2] at hup
  have hN2N3 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
  have herr : 8 * (N : ℝ) ^ 2 / W + 4 * (N : ℝ) ^ 3 / W < g / 4 := by
    have : 8 * (N : ℝ) ^ 2 / W + 4 * (N : ℝ) ^ 3 / W ≤ 12 * (N : ℝ) ^ 3 / W := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hWpos.le; nlinarith
    have h2 : 12 * (N : ℝ) ^ 3 / W < g / 4 := by
      rw [div_lt_iff₀ hWpos]
      have := (div_lt_iff₀ hg).1 hWbig
      nlinarith
    linarith
  have hkey : (1 - g / (4 * S)) * S = S - g / 4 := by field_simp
  have hchain := le_trans hlow (le_trans hfield hup)
  rw [← hSdef, hkey] at hchain
  have h4 : (n0 : ℝ) < g / 4 * Real.sqrt N := by
    have := (div_lt_iff₀ hg).1 hsqN
    nlinarith
  have hcS : c = S - g := by rw [hgdef]; ring
  rw [hcS] at hchain
  have hlin : (S - g / 4) * Real.sqrt N - (S - g + g / 4) * Real.sqrt N = g / 2 * Real.sqrt N := by
    ring
  have hg4 : g / 4 ≤ g / 4 * Real.sqrt N := by
    have := mul_le_mul_of_nonneg_left hsqN1 (by positivity : (0 : ℝ) ≤ g / 4)
    linarith
  linarith
