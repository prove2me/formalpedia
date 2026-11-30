-- Prove2me | solution 1 for FoundationsML.MultiClass.coupled_pnorm_probability_model
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:44:10.082494+00:00
-- url     : https://prove2.me/submissions/6ca15ac4-0138-46a5-a454-77307b7235cc

import Mathlib

open Finset Real

theorem solution {K : ℕ} (p p' : ℝ) (hp : 1 < p) (hp' : 1 < p') (q : Fin K → ℝ)
    (hq1 : ∑ c, q c = 1) (f : Fin K → ℝ)
    (hf : ∀ g : Fin K → ℝ, -∑ c, q c * f c + (1 / p) * (∑ k, |f k| ^ p') ^ (p / p') ≤
      -∑ c, q c * g c + (1 / p) * (∑ k, |g k| ^ p') ^ (p / p')) :
    0 < ∑ k, |f k| ^ p' ∧
    ∀ c, q c = (∑ k, |f k| ^ p') ^ ((p - p') / p') * (|f c| ^ (p' - 2) * f c) := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p' := by linarith
  set S := ∑ k, |f k| ^ p'
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => rpow_nonneg (abs_nonneg _) _
  -- S > 0
  have hSpos : 0 < S := by
    rcases hS0.lt_or_eq with h | hSz
    · exact h
    exfalso
    have hf0 : ∀ k, f k = 0 := by
      intro k
      have := (sum_eq_zero_iff_of_nonneg (fun k _ => rpow_nonneg (abs_nonneg (f k)) p')).1 hSz.symm k
        (mem_univ k)
      rw [rpow_eq_zero (abs_nonneg _) hp'0.ne'] at this
      exact abs_eq_zero.1 this
    obtain ⟨c, hc⟩ : ∃ c, 0 < q c := by
      by_contra hn; push Not at hn
      have : ∑ c, q c ≤ 0 := sum_nonpos fun c _ => hn c
      linarith
    set t := q c ^ (1 / (p - 1))
    have ht : 0 < t := rpow_pos_of_pos hc _
    set g : Fin K → ℝ := fun k => if k = c then t else 0
    have h := hf g
    have hW0 : -∑ c, q c * f c + (1 / p) * S ^ (p / p') = 0 := by
      have hS : S = 0 := hSz.symm
      rw [hS, zero_rpow (div_pos hp0 hp'0).ne']; simp [hf0]
    have hSg : ∑ k, |g k| ^ p' = t ^ p' := by
      simp only [g]
      rw [sum_eq_single c (fun k _ hk => by simp [hk, zero_rpow hp'0.ne']) (by simp)]
      simp [abs_of_pos ht]
    have hqg : ∑ k, q k * g k = q c * t := by
      simp only [g, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [hW0, hSg, hqg, ← rpow_mul ht.le] at h
    have e : p' * (p / p') = p := by field_simp
    rw [e] at h
    -- -q t + t^p/p < 0 since t^(p-1) = q
    have htq : t ^ (p - 1) = q c := by
      simp only [t]; rw [← rpow_mul hc.le]
      have hp1 : p - 1 ≠ 0 := by linarith
      have : 1 / (p - 1) * (p - 1) = 1 := by field_simp
      rw [this, rpow_one]
    have htp : t ^ p = q c * t := by
      rw [← htq, ← rpow_add_one ht.ne']; ring_nf
    have : -(q c * t) + 1 / p * t ^ p < 0 := by
      rw [htp]
      have hqt : 0 < q c * t := mul_pos hc ht
      have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
      nlinarith
    linarith
  refine ⟨hSpos, fun c => ?_⟩
  -- directional derivative along e_c
  set H : ℝ → ℝ := fun ε => -∑ k, q k * (f k + if k = c then ε else 0) +
    (1 / p) * (∑ k, |f k + if k = c then ε else 0| ^ p') ^ (p / p')
  have hloc : IsLocalMin H 0 := by
    refine Filter.Eventually.of_forall fun ε => ?_
    have h0 : H 0 = -∑ c, q c * f c + (1 / p) * S ^ (p / p') := by simp [H, S]
    rw [h0]; exact hf _
  have hSd : HasDerivAt (fun ε : ℝ => ∑ k, |f k + if k = c then ε else 0| ^ p')
      (p' * |f c| ^ (p' - 2) * f c) 0 := by
    have hterm : ∀ k, HasDerivAt (fun ε : ℝ => |f k + if k = c then ε else 0| ^ p')
        (if k = c then p' * |f c| ^ (p' - 2) * f c else 0) 0 := by
      intro k
      by_cases hk : k = c
      · subst hk
        simp only [if_true]
        have h1 := (hasDerivAt_abs_rpow (f k + 0) hp').comp (0 : ℝ) ((hasDerivAt_id (0:ℝ)).const_add (f k))
        simp only [add_zero, mul_one] at h1
        exact h1
      · simp only [hk, if_false, add_zero]
        exact hasDerivAt_const _ _
    have := HasDerivAt.fun_sum (u := univ) fun k _ => hterm k
    simpa [sum_ite_eq', mem_univ] using this
  have hS0' : (∑ k, |f k + if k = c then (0:ℝ) else 0| ^ p') = S := by simp [S]
  have hpow := hSd.rpow_const (p := p / p') (Or.inl (by rw [hS0']; exact hSpos.ne'))
  rw [hS0'] at hpow
  have hlin : HasDerivAt (fun ε : ℝ => -∑ k, q k * (f k + if k = c then ε else 0)) (-q c) 0 := by
    have hterm : ∀ k, HasDerivAt (fun ε : ℝ => q k * (f k + if k = c then ε else 0))
        (if k = c then q c else 0) 0 := by
      intro k
      by_cases hk : k = c
      · subst hk; simp only [if_true]
        simpa using ((hasDerivAt_id (0:ℝ)).const_add (f k)).const_mul (q k)
      · simp only [hk, if_false, add_zero]; exact hasDerivAt_const _ _
    have := (HasDerivAt.fun_sum (u := univ) fun k _ => hterm k).fun_neg
    simpa [sum_ite_eq', mem_univ] using this
  have hH := hlin.add (hpow.const_mul (1 / p))
  have hD := hloc.hasDerivAt_eq_zero hH
  have e : p / p' - 1 = (p - p') / p' := by field_simp
  rw [e] at hD
  have : 1 / p * (p' * |f c| ^ (p' - 2) * f c * (p / p') * S ^ ((p - p') / p')) =
      S ^ ((p - p') / p') * (|f c| ^ (p' - 2) * f c) := by
    field_simp
  linarith
