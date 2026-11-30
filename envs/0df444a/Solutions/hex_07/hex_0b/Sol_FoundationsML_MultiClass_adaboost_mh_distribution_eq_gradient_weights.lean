-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mh_distribution_eq_gradient_weights
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:18:03.036541+00:00
-- url     : https://prove2.me/submissions/dd5c5503-1c3f-4d4b-b425-6e1e748619d2

import Definitions.hex_9d.hex_3d.Def_FoundationsML_MultiClass_AdaBoostMH

open FoundationsML.Boosting FoundationsML.MultiClass

theorem solution {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (Y : Fin m → Fin k → ℝ) (hY : ∀ i l, Y i l = 1 ∨ Y i l = -1)
    (T : ℕ) (h : ℕ → X × Fin k → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, MHEpsilon S Y h t ≠ 0 ∧ MHEpsilon S Y h t ≠ 1) :
    ∀ t ≤ T, ∀ q : Fin m × Fin k, MHDist S Y h t q =
      Real.exp (-(Y q.1 q.2 * MHEnsemble S Y h t (S q.1, q.2))) /
        ∑ q' : Fin m × Fin k, Real.exp (-(Y q'.1 q'.2 * MHEnsemble S Y h t (S q'.1, q'.2))) := by
  intro t
  induction t with
  | zero =>
    intro _ q
    have hmk : (0 : ℝ) < m * k := by positivity
    simp [MHDist, MHEnsemble, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  | succ t ih =>
    intro ht q
    have htT : t < T := by omega
    have ih' := ih (by omega)
    set D := MHDist S Y h t with hDdef
    set F : ℝ := ∑ q' : Fin m × Fin k,
      Real.exp (-(Y q'.1 q'.2 * MHEnsemble S Y h t (S q'.1, q'.2))) with hF
    have hFpos : 0 < F := by
      have : Nonempty (Fin m × Fin k) := ⟨(⟨0, hm⟩, ⟨0, hk⟩)⟩
      exact Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
    have hD0 : ∀ q, 0 ≤ D q := fun q => by rw [ih' q]; exact div_nonneg (Real.exp_pos _).le hFpos.le
    have hD1 : ∑ q, D q = 1 := by
      simp only [ih', ← Finset.sum_div]; exact div_self hFpos.ne'
    set ε := ∑ q : Fin m × Fin k, D q * (if h t (S q.1, q.2) = Y q.1 q.2 then 0 else 1) with hε
    have hε' : ε = MHEpsilon S Y h t := rfl
    have hε0 : 0 ≤ ε := Finset.sum_nonneg fun q _ => mul_nonneg (hD0 q) (by split_ifs <;> norm_num)
    have hε1 : ε ≤ 1 := by
      rw [← hD1]
      exact Finset.sum_le_sum fun q _ => by
        have := hD0 q; split_ifs <;> nlinarith
    have hεpos : 0 < ε := lt_of_le_of_ne hε0 (fun h0 => (hne t htT).1 (hε' ▸ h0.symm))
    have hεlt : ε < 1 := lt_of_le_of_ne hε1 (fun h1 => (hne t htT).2 (hε' ▸ h1))
    set α := AdaBoostAlpha ε with hα
    -- ensemble update
    have hens : ∀ q : Fin m × Fin k, Y q.1 q.2 * MHEnsemble S Y h (t + 1) (S q.1, q.2) =
        Y q.1 q.2 * MHEnsemble S Y h t (S q.1, q.2) + α * (Y q.1 q.2 * h t (S q.1, q.2)) := by
      intro q
      simp only [MHEnsemble, Finset.sum_range_succ]
      rw [← hε']
      ring
    -- the product Y h is ±1 and its sign matches correctness
    have hsplit : ∀ q : Fin m × Fin k, Real.exp (-α * (Y q.1 q.2 * h t (S q.1, q.2))) =
        (if h t (S q.1, q.2) = Y q.1 q.2 then Real.exp (-α) else Real.exp α) := by
      intro q
      rcases hY q.1 q.2 with h1 | h1 <;> rcases hh t htT (S q.1, q.2) with h2 | h2 <;>
        simp [h1, h2] <;> norm_num
    have hea : Real.exp (-α) = Real.sqrt (ε / (1 - ε)) := by
      have : -α = Real.log (ε / (1 - ε)) / 2 := by
        rw [hα, AdaBoostAlpha, show ε / (1 - ε) = ((1 - ε) / ε)⁻¹ by rw [inv_div], Real.log_inv]
        ring
      rw [this, ← Real.log_sqrt (div_pos hεpos (by linarith)).le,
        Real.exp_log (Real.sqrt_pos.2 (div_pos hεpos (by linarith)))]
    have heb : Real.exp α = Real.sqrt ((1 - ε) / ε) := by
      have : α = Real.log ((1 - ε) / ε) / 2 := by rw [hα, AdaBoostAlpha]; ring
      rw [this, ← Real.log_sqrt (div_pos (by linarith) hεpos).le,
        Real.exp_log (Real.sqrt_pos.2 (div_pos (by linarith) hεpos))]
    have hZ : ∑ q, D q * Real.exp (-α * (Y q.1 q.2 * h t (S q.1, q.2))) =
        AdaBoostNormalizer ε := by
      have e1 : ∀ q : Fin m × Fin k, D q * Real.exp (-α * (Y q.1 q.2 * h t (S q.1, q.2))) =
          Real.exp (-α) * D q + (Real.exp α - Real.exp (-α)) *
            (D q * (if h t (S q.1, q.2) = Y q.1 q.2 then 0 else 1)) := by
        intro q; rw [hsplit]; split_ifs <;> ring
      simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, hD1, ← hε]
      rw [hea, heb, AdaBoostNormalizer, Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ 1 - ε),
        Real.sqrt_div' _ hεpos.le, Real.sqrt_mul hεpos.le]
      have hs1 := Real.sqrt_pos.2 hεpos
      have hs2 := Real.sqrt_pos.2 (by linarith : (0:ℝ) < 1 - ε)
      field_simp
      rw [Real.sq_sqrt hεpos.le, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - ε)]
      ring_nf
      try rw [Real.sq_sqrt hεpos.le, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - ε)]
      try ring
    have hZpos : 0 < AdaBoostNormalizer ε := by
      rw [AdaBoostNormalizer]
      have := Real.sqrt_pos.2 (mul_pos hεpos (by linarith : (0:ℝ) < 1 - ε))
      linarith
    have hFnew : ∑ q' : Fin m × Fin k,
        Real.exp (-(Y q'.1 q'.2 * MHEnsemble S Y h (t + 1) (S q'.1, q'.2))) =
        F * AdaBoostNormalizer ε := by
      rw [← hZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [hens, ih' q', neg_add, Real.exp_add]
      field_simp
    show D q * Real.exp (-AdaBoostAlpha ε * Y q.1 q.2 * h t (S q.1, q.2)) /
        AdaBoostNormalizer ε = _
    rw [hFnew, hens, ih' q, neg_add, Real.exp_add, ← hα]
    field_simp
