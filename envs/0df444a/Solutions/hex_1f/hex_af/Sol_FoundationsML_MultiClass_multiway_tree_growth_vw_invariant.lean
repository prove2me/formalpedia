-- Prove2me | solution 1 for FoundationsML.MultiClass.multiway_tree_growth_vw_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:48:53.284677+00:00
-- url     : https://prove2.me/submissions/63913d31-781f-47d1-b7d7-b7510e9c0d3e

import Mathlib

open Finset

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    let g : ℕ → ℝ := fun k => (1 - e k) / γ
    -- basic facts about e and g
    (e 1 = 1 ∧ (∀ n, 1 ≤ n → e (n + 1) = (1 - γ / n) * e n) ∧ (∀ n, 0 < e n) ∧
      (∀ k, 2 ≤ k → e k / k < e (k - 1) / (k - 1)) ∧ g 2 = 1) ∧
    -- Lemma 5.1, visit step: the invariant I(T) ≤ e(|T|) survives a visit of a leaf of
    -- maximal subleaf weight e(v)w/v
    (∀ {L : Type} [Fintype L] [DecidableEq L] (w : L → ℝ) (v : L → ℕ) (ℓ : L),
      (∀ l, 0 ≤ w l) → (∀ l, 1 ≤ v l) →
      (∀ l, e (v l) * w l / v l ≤ e (v ℓ) * w ℓ / v ℓ) →
      ∑ l, e (v l) * w l ≤ e (∑ l, v l) →
      ∑ l, e (Function.update v ℓ (v ℓ + 1) l) * w l ≤ e (∑ l, Function.update v ℓ (v ℓ + 1) l)) ∧
    -- Lemma 5.3: a γ-boosting branch with k children shrinks the index mass by the factor e(k)
    (∀ (k : ℕ) (I₀ I₁ : ℝ), 0 ≤ I₀ → γ * g k * I₀ ≤ I₀ - I₁ → I₁ ≤ e k * I₀) := by
  intro e g
  have hfac : ∀ i : ℕ, 0 < 1 - γ / ((i : ℝ) + 1) := by
    intro i
    have : γ / ((i : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    linarith
  have hepos : ∀ n, 0 < e n := fun n => prod_pos fun i _ => hfac i
  have hesucc : ∀ n, 1 ≤ n → e (n + 1) = (1 - γ / n) * e n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [e, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, prod_range_succ]
    push_cast; ring
  have he1 : e 1 = 1 := by simp [e]
  refine ⟨⟨he1, hesucc, hepos, fun k hk => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, hesucc (m + 1) (by omega)]
    have hp := hepos (m + 1)
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have e2 : (1 - γ / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = (m : ℝ) + 1 - γ := by field_simp
    nlinarith
  · have h2 : e 2 = 1 - γ := by simp [e]
    simp only [g, h2]; field_simp; ring
  · intro L _ _ w v ℓ hw hv hmax hinv
    set N := ∑ l, v l with hN
    have hNpos : 1 ≤ N := le_trans (hv ℓ) (single_le_sum (fun l _ => Nat.zero_le _) (mem_univ ℓ))
    have hvR : ∀ l, (0 : ℝ) < v l := fun l => by exact_mod_cast hv l
    -- new size
    have hN' : ∑ l, Function.update v ℓ (v ℓ + 1) l = N + 1 := by
      rw [hN, ← Finset.add_sum_erase _ _ (mem_univ ℓ), ← Finset.add_sum_erase _ _ (mem_univ ℓ)]
      rw [Function.update_self]
      have : ∑ l ∈ univ.erase ℓ, Function.update v ℓ (v ℓ + 1) l = ∑ l ∈ univ.erase ℓ, v l :=
        sum_congr rfl fun l hl => Function.update_of_ne (ne_of_mem_erase hl) _ _
      rw [this]; ring
    -- new index
    set I := ∑ l, e (v l) * w l with hI
    have hI' : ∑ l, e (Function.update v ℓ (v ℓ + 1) l) * w l =
        I - γ / v ℓ * (e (v ℓ) * w ℓ) := by
      rw [hI, ← Finset.add_sum_erase _ _ (mem_univ ℓ), ← Finset.add_sum_erase _ _ (mem_univ ℓ)]
      rw [Function.update_self, hesucc _ (hv ℓ)]
      have : ∑ l ∈ univ.erase ℓ, e (Function.update v ℓ (v ℓ + 1) l) * w l =
          ∑ l ∈ univ.erase ℓ, e (v l) * w l :=
        sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
      rw [this]; ring
    -- maximal subleaf weight is at least the average
    have havg : I ≤ (e (v ℓ) * w ℓ / v ℓ) * N := by
      have : ∀ l, e (v l) * w l = (v l : ℝ) * (e (v l) * w l / v l) := fun l => by
        field_simp [(hvR l).ne']
      calc I = ∑ l, (v l : ℝ) * (e (v l) * w l / v l) := sum_congr rfl fun l _ => this l
        _ ≤ ∑ l, (v l : ℝ) * (e (v ℓ) * w ℓ / v ℓ) :=
            sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hmax l) (hvR l).le
        _ = (e (v ℓ) * w ℓ / v ℓ) * N := by rw [← sum_mul, hN]; push_cast; ring
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hdrop : γ / N * I ≤ γ / v ℓ * (e (v ℓ) * w ℓ) := by
      have : I / N ≤ e (v ℓ) * w ℓ / v ℓ := by rw [div_le_iff₀ hNR]; exact havg
      calc γ / N * I = γ * (I / N) := by ring
        _ ≤ γ * (e (v ℓ) * w ℓ / v ℓ) := mul_le_mul_of_nonneg_left this hγ0.le
        _ = γ / v ℓ * (e (v ℓ) * w ℓ) := by ring
    rw [hI', hN', hesucc N hNpos]
    have hc : 0 ≤ 1 - γ / (N : ℝ) := by
      rw [sub_nonneg, div_le_one hNR]; have : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
      linarith
    have := mul_le_mul_of_nonneg_left hinv hc
    nlinarith
  · intro k I₀ I₁ hI₀ h
    simp only [g] at h
    have : γ * ((1 - e k) / γ) = 1 - e k := by field_simp
    rw [this] at h
    nlinarith
