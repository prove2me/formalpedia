-- Prove2me | solution 1 for SignOpNorm.lemma7_core_estimate
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T18:55:38.635814+00:00
-- url     : https://prove2.me/submissions/9c0e5059-8d67-4f16-b285-cde3bfd5fb67

import Theorems.hex_e6.hex_02.Thm_SignOpNorm_lemma2_reduction_to_h
import Theorems.hex_58.hex_d3.Thm_SignOpNorm_lemma3_rigidity
import Theorems.hex_0d.hex_fc.Thm_SignOpNorm_lemma5_Phi
open SignOpNorm

theorem solution (f : ℝ → ℝ) (a b : ℝ)
    (ha : ∀ x ∈ I, |f x| ≤ a) (hb : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ b * |x - y|) :
    ContinuousOn f I ∧ 0 ≤ a ∧ 0 ≤ b ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, hfun f x ≤ min (2 * a) (2 * b * x)) ∧
      J f ≤ Phi a b ∧ Phi a b ≤ M * (a + b) ∧ J f ≤ b) ∧
    (J f = b → ∀ x ∈ I, f x = f 0 + b * x) ∧
    (J f = M * (a + b) →
      a = c0 * b ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, hfun f x = min (2 * a) (2 * b * x)) := by
  have h1I : (1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hm1I : (-1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hposI : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∈ I := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hnegI : ∀ x ∈ Set.Icc (0 : ℝ) 1, -x ∈ I := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  -- `a ≥ 0`, `b ≥ 0`, and continuity (Lipschitz functions are continuous).
  have ha0 : 0 ≤ a := le_trans (abs_nonneg _) (ha 0 h0I)
  have hb0 : 0 ≤ b := by
    have h := hb 1 h1I (-1) hm1I
    rw [show |(1 : ℝ) - -1| = 2 by norm_num] at h
    linarith [abs_nonneg (f 1 - f (-1))]
  have hcont : ContinuousOn f I := by
    have hL : LipschitzOnWith (Real.toNNReal b) f I :=
      LipschitzOnWith.of_dist_le' (fun x hx y hy => by
        rw [Real.dist_eq, Real.dist_eq]
        exact hb x hx y hy)
    exact hL.continuousOn
  -- (a), pointwise: `h_f(x) ≤ min(2a, 2bx)` on `[0,1]`.
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, hfun f x ≤ min (2 * a) (2 * b * x) := by
    intro x hx
    unfold hfun
    apply le_min
    · linarith [(abs_le.mp (ha x (hposI x hx))).2, (abs_le.mp (ha (-x) (hnegI x hx))).1]
    · have h := hb x (hposI x hx) (-x) (hnegI x hx)
      rw [show x - -x = 2 * x by ring, abs_of_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ 2 * x)] at h
      linarith [le_abs_self (f x - f (-x))]
  -- Lemma 2: `J(f) = ∫_0^1 h_f`, with `h_f` continuous on `[0,1]`.
  obtain ⟨hhc, -, -, hJ⟩ := lemma2_reduction_to_h f hcont
  have hhI : IntervalIntegrable (hfun f) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hhc
  have hmin_c : Continuous (fun x : ℝ => min (2 * a) (2 * b * x)) :=
    continuous_const.min (continuous_const.mul continuous_id)
  have hJPhi : J f ≤ Phi a b := by
    rw [hJ]
    unfold Phi
    exact intervalIntegral.integral_mono_on zero_le_one hhI (hmin_c.intervalIntegrable 0 1) hpt
  -- Lemma 5(c): `Φ(a,b) ≤ M(a+b)` with equality iff `a = c₀ b`, and `Φ(a,b) ≤ b`.
  obtain ⟨hP1, hPiff, hPb⟩ := (lemma5_Phi a b ha0 hb0).2.2
  refine ⟨hcont, ha0, hb0, ⟨hpt, hJPhi, hP1, hJPhi.trans hPb⟩, ?_, ?_⟩
  · -- (b): `J(f) = b` forces `f(x) = f(0) + b x`.
    intro hJb x hx
    have hlin : ∫ t in (0 : ℝ)..1, 2 * b * t = b := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    have hg0 := lemma3_rigidity (fun t => 2 * b * t - hfun f t)
      (((continuous_const.mul continuous_id).continuousOn).sub hhc)
      (fun t ht => by
        show 0 ≤ 2 * b * t - hfun f t
        linarith [(le_min_iff.mp (hpt t ht)).2])
      (by
        show ∫ t in (0 : ℝ)..1, (2 * b * t - hfun f t) = 0
        have hlinI : IntervalIntegrable (fun t : ℝ => 2 * b * t) MeasureTheory.volume 0 1 :=
          (continuous_const.mul continuous_id).intervalIntegrable 0 1
        rw [intervalIntegral.integral_sub hlinI hhI, hlin, ← hJ]
        linarith)
    have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 + b * t ∧ f (-t) = f 0 - b * t := by
      intro t ht
      have hh : f t - f (-t) = 2 * b * t := by
        have := hg0 t ht
        simp only [hfun] at this
        linarith
      have e1 := hb t (hposI t ht) 0 h0I
      have e2 := hb 0 h0I (-t) (hnegI t ht)
      rw [sub_zero, abs_of_nonneg ht.1] at e1
      rw [show (0 : ℝ) - -t = t by ring, abs_of_nonneg ht.1] at e2
      have u1 := le_abs_self (f t - f 0)
      have u2 := le_abs_self (f 0 - f (-t))
      constructor <;> linarith
    rcases le_total 0 x with hx0 | hx0
    · exact (key x ⟨hx0, hx.2⟩).1
    · have h := (key (-x) ⟨by linarith, by linarith [hx.1]⟩).2
      rw [neg_neg] at h
      rw [h]
      ring
  · -- (c): `J(f) = M(a+b)` forces `a = c₀ b` and `h_f = min(2a, 2bx)`.
    intro hJM
    have hPeq : Phi a b = M * (a + b) := le_antisymm hP1 (by rw [← hJM]; exact hJPhi)
    refine ⟨hPiff.mp hPeq, ?_⟩
    have hg0 := lemma3_rigidity (fun t => min (2 * a) (2 * b * t) - hfun f t)
      (hmin_c.continuousOn.sub hhc)
      (fun t ht => by
        show 0 ≤ min (2 * a) (2 * b * t) - hfun f t
        linarith [hpt t ht])
      (by
        show ∫ t in (0 : ℝ)..1, (min (2 * a) (2 * b * t) - hfun f t) = 0
        rw [intervalIntegral.integral_sub (hmin_c.intervalIntegrable 0 1) hhI, ← hJ]
        unfold Phi at hPeq
        linarith)
    intro x hx
    have := hg0 x hx
    linarith
