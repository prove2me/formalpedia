-- Prove2me | solution 1 for KRS2010.examples
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:36:31.66063+00:00
-- url     : https://prove2.me/submissions/99f6ef4d-e85b-4a7e-beea-0cc7b9cd9993

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

lemma krs_logconvex_antitone (f u₁ u₂ : ℝ → ℝ)
    (h₁ : ConvexOn ℝ (Ioi 0) u₁) (h₂ : ConvexOn ℝ (Ioi 0) u₂)
    (a₁ : AntitoneOn u₁ (Ioi 0)) (a₂ : AntitoneOn u₂ (Ioi 0))
    (hf : ∀ x > (0 : ℝ), f x = Real.exp (max (u₁ x) (u₂ x))) :
    KRS2010.LogConvexPositive f ∧ AntitoneOn f (Ioi 0) := by
  refine ⟨Or.inr ⟨fun x hx => by rw [hf x hx]; positivity, ?_⟩, ?_⟩
  · refine (h₁.sup h₂).congr ?_
    intro x hx
    show max (u₁ x) (u₂ x) = Real.log (f x)
    rw [hf x hx, Real.log_exp]
  · intro x hx y hy hxy
    rw [hf x hx, hf y hy]
    exact Real.exp_le_exp.mpr (max_le_max (a₁ hx hy hxy) (a₂ hx hy hxy))

lemma krs_not_diff (f g₁ g₂ : ℝ → ℝ) (c d₁ d₂ : ℝ)
    (h₁ : HasDerivAt g₁ d₁ c) (h₂ : HasDerivAt g₂ d₂ c)
    (e₁ : ∀ x ≤ c, f x = g₁ x) (e₂ : ∀ x ≥ c, f x = g₂ x) (hne : d₁ ≠ d₂) :
    ¬ DifferentiableAt ℝ f c := by
  intro hd
  have hD := hd.hasDerivAt
  have k₁ : HasDerivWithinAt g₁ (deriv f c) (Iic c) c :=
    hD.hasDerivWithinAt.congr_of_mem (fun x hx => (e₁ x hx).symm) self_mem_Iic
  have k₂ : HasDerivWithinAt g₂ (deriv f c) (Ici c) c :=
    hD.hasDerivWithinAt.congr_of_mem (fun x hx => (e₂ x hx).symm) self_mem_Ici
  have q₁ := (uniqueDiffOn_Iic c c self_mem_Iic).eq_deriv _ k₁ h₁.hasDerivWithinAt
  have q₂ := (uniqueDiffOn_Ici c c self_mem_Ici).eq_deriv _ k₂ h₂.hasDerivWithinAt
  exact hne (q₁.symm.trans q₂)

lemma krs_ex1 (l₁ l₂ : ℝ) (h0 : 0 < l₂) (h12 : l₂ < l₁) (h2 : l₁ < 2) :
    (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) ∧
      AntitoneOn (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (1)) := by
  simp only [Real.rpow_eq_pow]
  set f : ℝ → ℝ := fun x => if x < 1 then x ^ (-1-l₁) else x ^ (-1-l₂) with hfdef
  have hconv : ∀ l : ℝ, 0 ≤ 1 + l → ConvexOn ℝ (Ioi 0) (fun x : ℝ => Real.log x * (-1 - l)) := by
    intro l hl
    refine (strictConcaveOn_log_Ioi.concaveOn.neg.smul hl).congr ?_
    intro x _
    simp only [Pi.neg_apply, smul_eq_mul]
    ring
  have hanti : ∀ l : ℝ, 0 ≤ 1 + l → AntitoneOn (fun x : ℝ => Real.log x * (-1 - l)) (Ioi 0) := by
    intro l hl x hx y hy hxy
    have := Real.log_le_log hx hxy
    simp only
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 2
  · -- integrability
    apply Integrable.lintegral_lt_top
    have hs : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hs]
    refine IntegrableOn.union ?_ ?_
    · have hi : IntegrableOn (fun x : ℝ => x ^ (1 - l₁)) (Ioc 0 1) := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
      refine hi.congr_fun ?_ measurableSet_Ioc
      intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hm : min 1 (x ^ 2) = x ^ 2 := min_eq_right (by nlinarith)
      have hfx : f x = x ^ (-1 - l₁) := by
        rcases hx1.lt_or_eq with h | h
        · simp [hfdef, h]
        · subst h; simp [hfdef]
      change x ^ (1 - l₁) = min 1 (x ^ 2) * f x
      rw [hm, hfx, ← Real.rpow_natCast, ← Real.rpow_add hx0]
      norm_num
      ring_nf
    · have hi : IntegrableOn (fun x : ℝ => x ^ (-1 - l₂)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine hi.congr_fun ?_ measurableSet_Ioi
      intro x hx
      have hx1 : (1 : ℝ) < x := hx
      have hm : min 1 (x ^ 2) = 1 := min_eq_left (by nlinarith)
      simp [hm, not_lt.mpr hx1.le]
  · -- non-differentiability
    refine krs_not_diff f (fun x => x ^ (-1 - l₁)) (fun x => x ^ (-1 - l₂)) 1
      ((-1 - l₁) * (1 : ℝ) ^ (-1 - l₁ - 1)) ((-1 - l₂) * (1 : ℝ) ^ (-1 - l₂ - 1))
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero))
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)) ?_ ?_ ?_
    · intro x hx
      rcases hx.lt_or_eq with h | h
      · simp [hfdef, h]
      · subst h; simp [hfdef]
    · intro x hx
      simp [hfdef, not_lt.mpr hx]
    · simp only [Real.one_rpow, mul_one]
      intro h; linarith
  all_goals
    have key := krs_logconvex_antitone f _ _ (hconv l₁ (by linarith)) (hconv l₂ (by linarith))
      (hanti l₁ (by linarith)) (hanti l₂ (by linarith)) (by
        intro x hx
        have hx' : (0 : ℝ) < x := hx
        by_cases h : x < 1
        · have hl : Real.log x < 0 := Real.log_neg hx' h
          simp only [hfdef, h, if_true, Real.rpow_def_of_pos hx']
          rw [max_eq_left (by nlinarith)]
        · have hl : 0 ≤ Real.log x := Real.log_nonneg (not_lt.mp h)
          simp only [hfdef, h, if_false, Real.rpow_def_of_pos hx']
          rw [max_eq_right (by nlinarith)])
  · exact key.1
  · exact key.2

lemma krs_ex2 (l : ℝ) (h0 : 0 < l) (h1 : l < 1) :
    (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) ∧
      AntitoneOn (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (1/(1-l))) := by
  set c : ℝ := 1 / (1 - l) with hc
  set f : ℝ → ℝ := fun x => if x < c then Real.exp (2-x) else Real.exp (1-l*x) with hfdef
  have h1l : 0 < 1 - l := by linarith
  have hcc : 2 - c = 1 - l * c := by rw [hc]; field_simp; ring
  have haff : ∀ a b : ℝ, ConvexOn ℝ (Ioi 0) (fun x : ℝ => a - b * x) := by
    intro a b
    refine ⟨convex_Ioi 0, ?_⟩
    intro x _ y _ p q _ _ hpq
    simp only [smul_eq_mul]
    have : q = 1 - p := by linarith
    subst this
    apply le_of_eq
    ring
  have key := krs_logconvex_antitone f (fun x => 2 - 1 * x) (fun x => 1 - l * x)
    (haff 2 1) (haff 1 l)
    (fun x _ y _ hxy => by simp only; linarith)
    (fun x _ y _ hxy => by simp only; nlinarith) (by
      intro x hx
      by_cases h : x < c
      · have : x * (1 - l) < 1 := by rw [hc] at h; rwa [lt_div_iff₀ h1l] at h
        simp only [hfdef, h, if_true]
        rw [max_eq_left (by nlinarith)]; ring_nf
      · have : 1 ≤ x * (1 - l) := by
          rw [hc, not_lt] at h; rwa [div_le_iff₀ h1l] at h
        simp only [hfdef, h, if_false]
        rw [max_eq_right (by nlinarith)])
  refine ⟨key.1, key.2, ?_, ?_⟩
  · apply Integrable.lintegral_lt_top
    have hg : IntegrableOn (fun x : ℝ => Real.exp 2 * Real.exp (-l * x)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 h0).const_mul _
    refine hg.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine Measurable.mul (by fun_prop) ?_
      exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall ?_)
      intro x hx
      have hx' : (0 : ℝ) < x := hx
      have hfpos : 0 < f x := by simp only [hfdef]; split_ifs <;> positivity
      have hfle : f x ≤ Real.exp 2 * Real.exp (-l * x) := by
        rw [← Real.exp_add]
        simp only [hfdef]
        split_ifs
        · exact Real.exp_le_exp.mpr (by nlinarith)
        · exact Real.exp_le_exp.mpr (by nlinarith)
      have hm0 : 0 ≤ min 1 (x ^ 2) := le_min zero_le_one (sq_nonneg x)
      have hm1 : min 1 (x ^ 2) ≤ 1 := min_le_left _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 hfpos.le)]
      calc min 1 (x ^ 2) * f x ≤ 1 * f x := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hfle
  · refine krs_not_diff f (fun x => Real.exp (2 - x)) (fun x => Real.exp (1 - l * x)) c
      (Real.exp (2 - c) * (-1)) (Real.exp (1 - l * c) * (-l)) ?_ ?_ ?_ ?_ ?_
    · exact ((hasDerivAt_id c).const_sub 2).exp.congr_deriv (by simp)
    · exact (((hasDerivAt_id c).const_mul l).const_sub 1).exp.congr_deriv (by simp)
    · intro x hx
      rcases hx.lt_or_eq with h | h
      · simp [hfdef, h]
      · subst h; simp [hfdef, hcc]
    · intro x hx
      simp [hfdef, not_lt.mpr hx]
    · rw [hcc]
      intro h
      have hE := Real.exp_pos (1 - l * c)
      have : Real.exp (1 - l * c) * (1 - l) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h' <;> linarith

theorem solution
 :
    (∀ l₁ l₂ : ℝ, 0 < l₂ → l₂ < l₁ → l₁ < 2 → (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) ∧
      AntitoneOn (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (1))) ∧
      (∀ l : ℝ, 0 < l → l < 1 → (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) ∧
      AntitoneOn (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (1/(1-l)))) :=
  ⟨fun l₁ l₂ h0 h12 h2 => krs_ex1 l₁ l₂ h0 h12 h2, fun l h0 h1 => krs_ex2 l h0 h1⟩
