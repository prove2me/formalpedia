-- Prove2me | solution 1 for TrustIPM.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T17:23:21.148626+00:00
-- url     : https://prove2.me/submissions/de0252f7-5b2f-4f67-9b26-c6f28aa2abfb

import Mathlib
import Definitions.hex_74.hex_b7.Def_TrustIPM_IsTakeStep
import Theorems.hex_2d.hex_75.Thm_TrustIPM_lemma_2
import Theorems.hex_15.hex_14.Thm_TrustIPM_lemma_5
import Theorems.hex_6f.hex_49.Thm_TrustIPM_eq_21
open scoped InnerProductSpace RealInnerProductSpace

open TrustIPM

private lemma isOpen_feasibleSet {n m : ℕ} (a : Fin m → E n → ℝ)
    (hcont : ∀ i, Continuous (a i)) : IsOpen (feasibleSet a) := by
  have heq : feasibleSet a = ⋂ i : Fin m, (a i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [feasibleSet]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioi.preimage (hcont i))

private lemma inner_gradient_eq_fderiv {n : ℕ} (w : E n → ℝ) (x v : E n) :
    ⟪gradient w x, v⟫_ℝ = fderiv ℝ w x v := by
  change (InnerProductSpace.toDual ℝ (E n) ((InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ w x))) v = _
  rw [LinearIsometryEquiv.apply_symm_apply]

private lemma differentiable_gradient {n : ℕ} (w : E n → ℝ) (hw : Differentiable ℝ (fderiv ℝ w)) :
    Differentiable ℝ (gradient w) := by
  change Differentiable ℝ (fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ w x))
  exact (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.differentiable.comp hw

private lemma hasFDerivAt_eval_fderiv {n : ℕ} (w : E n → ℝ) (hw : Differentiable ℝ (fderiv ℝ w))
    (x v : E n) :
    HasFDerivAt (fun z => fderiv ℝ w z v) ((fderiv ℝ (fderiv ℝ w) x).flip v) x := by
  simpa using (hw x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)

private lemma inner_hess_eq_snd_fderiv {n : ℕ} (w : E n → ℝ) (hw : Differentiable ℝ (fderiv ℝ w))
    (x u v : E n) :
    ⟪hess w x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ w) x u v := by
  have h1 : HasFDerivAt (fun z => ⟪v, gradient w z⟫_ℝ)
      ((innerSL ℝ v).comp (hess w x)) x :=
    (innerSL ℝ v).hasFDerivAt.comp x (differentiable_gradient w hw x).hasFDerivAt
  have h2 : HasFDerivAt (fun z => fderiv ℝ w z v)
      ((fderiv ℝ (fderiv ℝ w) x).flip v) x :=
    hasFDerivAt_eval_fderiv w hw x v
  have hfun : (fun z => ⟪v, gradient w z⟫_ℝ) = (fun z => fderiv ℝ w z v) := by
    funext z; rw [real_inner_comm]; exact inner_gradient_eq_fderiv w z v
  rw [hfun] at h1
  have heq := congrArg (fun L : E n →L[ℝ] ℝ => L u) (h1.unique h2)
  rw [real_inner_comm]
  simpa [hess, innerSL_apply_apply] using heq

private lemma symm_bilinear_bound {n : ℕ} (B : E n →L[ℝ] E n →L[ℝ] ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hsym : ∀ u v, B u v = B v u) (hdiag : ∀ v, ‖v‖ ≤ 1 → |B v v| ≤ L) (u v : E n) :
    |B u v| ≤ L * ‖u‖ * ‖v‖ := by
  have hdiag_all : ∀ x : E n, |B x x| ≤ L * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnorm : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
        simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
      have h1 := hdiag (‖x‖⁻¹ • x) hnorm
      simp only [map_smul, smul_apply, smul_eq_mul] at h1
      have h2 : |‖x‖⁻¹ * (‖x‖⁻¹ * B x x)| = (‖x‖ ^ 2)⁻¹ * |B x x| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]; ring
      rw [h2] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * ((‖x‖ ^ 2)⁻¹ * |B x x|) = |B x x| := by
        field_simp [ne_of_gt hpos]
      linarith
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u₀ := ‖u‖⁻¹ • u
  set v₀ := ‖v‖⁻¹ • v
  have hu0 : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ (ne_of_gt hup)]
  have hv0 : ‖v₀‖ = 1 := by simp [v₀, norm_smul, inv_mul_cancel₀ (ne_of_gt hvp)]
  have hpol : 4 * B u₀ v₀ = B (u₀ + v₀) (u₀ + v₀) - B (u₀ - v₀) (u₀ - v₀) := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsym v₀ u₀]
    ring
  have hpara : ‖u₀ + v₀‖ ^ 2 + ‖u₀ - v₀‖ ^ 2 = 4 := by
    have h1 := parallelogram_law_with_norm ℝ u₀ v₀
    rw [hu0, hv0] at h1
    nlinarith
  have hunit : |B u₀ v₀| ≤ L := by
    have h1 : 4 * |B u₀ v₀| ≤ |B (u₀ + v₀) (u₀ + v₀)| + |B (u₀ - v₀) (u₀ - v₀)| := by
      have : |4 * B u₀ v₀| = 4 * |B u₀ v₀| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [← this, hpol]
      exact abs_sub _ _
    have h2 := hdiag_all (u₀ + v₀)
    have h3 := hdiag_all (u₀ - v₀)
    nlinarith
  have hscale : B u v = ‖u‖ * ‖v‖ * B u₀ v₀ := by
    have hu' : u = ‖u‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hup)]
    have hv' : v = ‖v‖ • v₀ := by simp [v₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hvp)]
    conv_lhs => rw [hu', hv']
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hscale, abs_mul, abs_mul, abs_of_pos hup, abs_of_pos hvp]
  have hmul := mul_le_mul_of_nonneg_left hunit (mul_nonneg (le_of_lt hup) (le_of_lt hvp))
  linarith

private lemma hess_norm_le_of_lip1 {n m : ℕ} (a : Fin m → E n → ℝ)
    (ha_cont : ∀ i, Continuous (a i)) (w : E n → ℝ) (L₁ : ℝ) (hL₁ : 0 < L₁)
    (hw : ThriceDifferentiable w) (hlip1 : HasLipDerivOnDir 1 L₁ w (feasibleSet a))
    (x : E n) (hx : x ∈ feasibleSet a) :
    ‖hess w x‖ ≤ L₁ := by
  have hdiag : ∀ v : E n, ‖v‖ ≤ 1 → |fderiv ℝ (fderiv ℝ w) x v v| ≤ L₁ := by
    intro v hv
    let g : ℝ → ℝ := fun θ => w (x + θ • v)
    let S : Set ℝ := {θ : ℝ | x + θ • v ∈ feasibleSet a}
    have hS_open : IsOpen S :=
      (isOpen_feasibleSet a ha_cont).preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h0S : (0 : ℝ) ∈ S := by simpa [S] using hx
    have hline : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v θ := fun θ => by
      simpa using (hasDerivAt_const θ x).fun_add ((hasDerivAt_id θ).smul_const v)
    have h1 : ∀ θ, deriv g θ = fderiv ℝ w (x + θ • v) v := fun θ =>
      ((hw.1 (x + θ • v)).hasFDerivAt.comp_hasDerivAt θ (hline θ)).deriv
    have h2 : ∀ θ, iteratedDeriv 2 g θ = fderiv ℝ (fderiv ℝ w) (x + θ • v) v v := by
      intro θ
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have heq : deriv g = fun t => fderiv ℝ w (x + t • v) v := funext h1
      rw [heq]
      simpa [Function.comp_def] using
        ((hasFDerivAt_eval_fderiv w hw.2.1 (x + θ • v) v).comp_hasDerivAt θ (hline θ)).deriv
    have hdiff : ∀ k ≤ 1, ∀ θ ∈ S, DifferentiableAt ℝ (iteratedDeriv k g) θ := by
      intro k hk θ _
      interval_cases k
      · rw [iteratedDeriv_zero]
        exact ((hw.1 (x + θ • v)).hasFDerivAt.comp_hasDerivAt θ (hline θ)).differentiableAt
      · rw [iteratedDeriv_one]
        have heq : deriv g = fun t => fderiv ℝ w (x + t • v) v := funext h1
        rw [heq]
        exact ((hasFDerivAt_eval_fderiv w hw.2.1 (x + θ • v) v).comp_hasDerivAt θ
          (hline θ)).differentiableAt
    have hiff := TrustIPM.lemma_2 g 1 L₁ S hL₁ hS_open hdiff
    have hval := hiff.mp (hlip1 x hx v hv) 0 h0S
    simpa [g, h2] using hval
  have hbilin : ∀ u v, |fderiv ℝ (fderiv ℝ w) x u v| ≤ L₁ * ‖u‖ * ‖v‖ :=
    symm_bilinear_bound (fderiv ℝ (fderiv ℝ w) x) L₁ (le_of_lt hL₁)
      (fun u v => second_derivative_symmetric (fun z => (hw.1 z).hasFDerivAt) (hw.2.1 x).hasFDerivAt u v)
      hdiag
  apply ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hL₁)
  intro u
  by_cases hhu : hess w x u = 0
  · rw [hhu, norm_zero]; positivity
  · have hpos : 0 < ‖hess w x u‖ := norm_pos_iff.mpr hhu
    have h1 : ‖hess w x u‖ ^ 2 ≤ L₁ * ‖u‖ * ‖hess w x u‖ := by
      calc ‖hess w x u‖ ^ 2 = ⟪hess w x u, hess w x u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ ≤ |⟪hess w x u, hess w x u⟫_ℝ| := le_abs_self _
        _ = |fderiv ℝ (fderiv ℝ w) x u (hess w x u)| := by rw [inner_hess_eq_snd_fderiv w hw.2.1]
        _ ≤ L₁ * ‖u‖ * ‖hess w x u‖ := hbilin u (hess w x u)
    nlinarith

private lemma norm2_le_norm1 {m : ℕ} (y : Fin m → ℝ) : norm2 y ≤ norm1 y := by
  unfold norm2 norm1
  have hnn : 0 ≤ ∑ i : Fin m, |y i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h1 : |y i| * |y i| ≤ |y i| * ∑ j : Fin m, |y j| :=
    mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)) (abs_nonneg _)
  simpa [sq, abs_mul_abs_self] using h1

private lemma norm2_scaledSlackDir_smul {n m : ℕ} (a : Fin m → E n → ℝ) (x d : E n) (α : ℝ)
    (hα : 0 ≤ α) :
    norm2 (scaledSlackDir a x (α • d)) = α * norm2 (scaledSlackDir a x d) := by
  unfold norm2 scaledSlackDir jac
  have heq : (∑ i : Fin m, (fderiv ℝ (a i) x (α • d) / a i x) ^ 2) =
      α ^ 2 * ∑ i : Fin m, (fderiv ℝ (a i) x d / a i x) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
    ring
  rw [heq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]

private lemma model_inner_grad_nonpos {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (μ r : ℝ) (x d : E n) (hd : d ∈ Metric.closedBall 0 r)
    (hmin : IsMinOn (model f a μ x) (Metric.closedBall 0 r) d) :
    ⟪gradient (barrier f a μ) x, d⟫_ℝ ≤ 0 := by
  have hneg : -d ∈ Metric.closedBall (0 : E n) r := by
    simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hd
  have hle : model f a μ x d ≤ model f a μ x (-d) := hmin hneg
  unfold model trsModel at hle
  simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg] at hle
  linarith

private lemma model_smul_le_sq {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (μ α : ℝ) (x d : E n) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hg : ⟪gradient (barrier f a μ) x, d⟫_ℝ ≤ 0) :
    model f a μ x (α • d) ≤ α ^ 2 * model f a μ x d := by
  unfold model trsModel
  simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have h1 : 0 ≤ α * (1 - α) := mul_nonneg hα0 (by linarith)
  have h2 : α * (1 - α) * ⟪gradient (barrier f a μ) x, d⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1 hg
  linarith

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (L₁ L₂ μ τl η : ℝ) (x d xp : E n) (yp : Fin m → ℝ) (hA1 : Assumption1 f a L₁ L₂)
    (hA3 : Assumption3 L₁ L₂ μ τl) (hx : x ∈ feasibleSet a) (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 5)
    (hstep : IsTakeStep f a μ L₁ η x d xp yp) :
    segment ℝ x xp ⊆ feasibleSet a ∧
      barrier f a μ xp - barrier f a μ x ≤
        7 / 3 * μ * η ^ 3 + max (model f a μ x d) (-(η ^ 2 * μ) / 3) := by
  have hL₁ : 0 < L₁ := hA1.1
  have hL₂ : 0 < L₂ := hA1.2.1
  have hμ : 0 < μ := by
    have hpos : 0 < L₂ ^ 2 * μ / L₁ ^ 3 := hA3.2.2.1
    have hden : 0 < L₁ ^ 3 := pow_pos hL₁ 3
    have hnum : 0 < L₂ ^ 2 * μ := (div_pos_iff_of_pos_right hden).mp hpos
    exact pos_of_mul_pos_right hnum (sq_nonneg L₂)
  rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
  · have hr0 : trRadius a μ L₁ 0 x = 0 := by simp [trRadius]
    have hd0 : d = 0 := by
      have hmem := hstep.1.1
      rw [hr0, Metric.mem_closedBall, dist_zero_right] at hmem
      exact norm_le_zero_iff.mp hmem
    have hxp : xp = x := by rw [hstep.2.1, hd0, smul_zero, add_zero]
    rw [hxp, hd0]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [segment_same, Set.mem_singleton_iff] at hz
      subst hz; exact hx
    · simp [model, trsModel]
  · set y := centralDual a μ x
    set r := trRadius a μ L₁ η x
    set α := stepSize a η x d
    have hny_nn : 0 ≤ norm1 y := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hden_pos : 0 < L₁ * (1 + norm1 y) := by positivity
    have hr_pos : 0 < r := by
      unfold r trRadius
      positivity
    have hr_sq : r ^ 2 = η ^ 2 * μ / (4 * (L₁ * (1 + norm1 y))) := by
      change (η / 2 * Real.sqrt (μ / (L₁ * (1 + norm1 y)))) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hden_pos]; ring
    have hd_le_r : ‖d‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hstep.1.1
    have hα_pos : 0 < α := by
      unfold α stepSize
      split_ifs with hs0
      · norm_num
      · have hs_pos : 0 < norm2 (scaledSlackDir a x d) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        exact lt_min (div_pos hη_pos hs_pos) one_pos
    have hα_le_one : α ≤ 1 := by
      unfold α stepSize
      split_ifs
      · exact le_rfl
      · exact min_le_right _ _
    have hα_s_le : α * norm2 (scaledSlackDir a x d) ≤ η := by
      unfold α stepSize
      split_ifs with hs0
      · rw [hs0, mul_zero]; exact hη₀
      · have hs_pos : 0 < norm2 (scaledSlackDir a x d) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        have h1 : min (η / norm2 (scaledSlackDir a x d)) 1 ≤ η / norm2 (scaledSlackDir a x d) :=
          min_le_left _ _
        calc min (η / norm2 (scaledSlackDir a x d)) 1 * norm2 (scaledSlackDir a x d)
            ≤ (η / norm2 (scaledSlackDir a x d)) * norm2 (scaledSlackDir a x d) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hs_pos)
          _ = η := div_mul_cancel₀ η hs0
    have hHf : ‖hess f x‖ ≤ L₁ :=
      hess_norm_le_of_lip1 a (fun i => (hA1.2.2.2.1 i).1.continuous) f L₁ hL₁
        hA1.2.2.1 hA1.2.2.2.2.1 x hx
    have hHa : ∀ i, ‖hess (a i) x‖ ≤ L₁ := fun i =>
      hess_norm_le_of_lip1 a (fun j => (hA1.2.2.2.1 j).1.continuous) (a i) L₁ hL₁
        (hA1.2.2.2.1 i) (hA1.2.2.2.2.2.2 i).1 x hx
    -- Part 1: model f a μ x (α • d) ≤ max (model f a μ x d) (-(η^2 * μ) / 3)
    have hpred : model f a μ x (α • d) ≤ max (model f a μ x d) (-(η ^ 2 * μ) / 3) := by
      rcases eq_or_lt_of_le hα_le_one with hα1 | hα_lt
      · rw [hα1, one_smul]; exact le_max_left _ _
      · have hs_ne : norm2 (scaledSlackDir a x d) ≠ 0 := by
          intro h0
          have : α = 1 := by simp [α, stepSize, h0]
          linarith
        have hs_pos : 0 < norm2 (scaledSlackDir a x d) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs_ne)
        have hdef : α = min (η / norm2 (scaledSlackDir a x d)) 1 := by
          simp [α, stepSize, hs_ne]
        have hη_div_lt : η / norm2 (scaledSlackDir a x d) < 1 := by
          rw [hdef, min_lt_iff] at hα_lt
          rcases hα_lt with h | h
          · exact h
          · exact absurd h (lt_irrefl 1)
        have hα_eq : α = η / norm2 (scaledSlackDir a x d) := by
          rw [hdef]; exact min_eq_left (le_of_lt hη_div_lt)
        have hs_gt_η : η < norm2 (scaledSlackDir a x d) := (div_lt_one hs_pos).mp hη_div_lt
        have h21 := TrustIPM.eq_21 hn hm f a L₁ μ r x d hA1.2.2.1 hA1.2.2.2.1 hμ hL₁ hx
          (le_of_lt hr_pos) hstep.1.1 hstep.1.2 hHf hHa
        have hm0 : model f a μ x d ≤ 0 := by
          have h0mem : (0 : E n) ∈ Metric.closedBall 0 r := by simp [le_of_lt hr_pos]
          have hle := hstep.1.2 h0mem
          simpa [model, trsModel] using hle
        have hnum_nn : 0 ≤ (L₁ * (1 + norm1 y) * ‖d‖ ^ 2 - 2 * model f a μ x d) / μ := by
          have h1 : 0 ≤ L₁ * (1 + norm1 y) * ‖d‖ ^ 2 := by positivity
          exact div_nonneg (by linarith) (le_of_lt hμ)
        have hs_sq : norm2 (scaledSlackDir a x d) ^ 2 ≤
            (L₁ * (1 + norm1 y) * ‖d‖ ^ 2 - 2 * model f a μ x d) / μ := by
          have hsq := pow_le_pow_left₀ (le_of_lt hs_pos) h21 2
          rwa [Real.sq_sqrt hnum_nn] at hsq
        have hd_term : L₁ * (1 + norm1 y) * ‖d‖ ^ 2 ≤ η ^ 2 * μ / 4 := by
          have hdsq : ‖d‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd_le_r 2
          calc L₁ * (1 + norm1 y) * ‖d‖ ^ 2
              ≤ L₁ * (1 + norm1 y) * r ^ 2 :=
                mul_le_mul_of_nonneg_left hdsq (le_of_lt hden_pos)
            _ = η ^ 2 * μ / 4 := by
                rw [hr_sq]
                field_simp [ne_of_gt hden_pos]
        have hmul_s : μ * norm2 (scaledSlackDir a x d) ^ 2 ≤
            η ^ 2 * μ / 4 - 2 * model f a μ x d := by
          have h1 : norm2 (scaledSlackDir a x d) ^ 2 * μ ≤
              L₁ * (1 + norm1 y) * ‖d‖ ^ 2 - 2 * model f a μ x d :=
            (le_div_iff₀ hμ).mp hs_sq
          linarith
        have hη_sq_lt : μ * η ^ 2 < μ * norm2 (scaledSlackDir a x d) ^ 2 := by
          have h1 : η ^ 2 < norm2 (scaledSlackDir a x d) ^ 2 :=
            pow_lt_pow_left₀ hs_gt_η (le_of_lt hη_pos) (by norm_num)
          exact mul_lt_mul_of_pos_left h1 hμ
        have hmd_lt : model f a μ x d < -(3 / 8) * η ^ 2 * μ := by linarith
        have hmul_s3 : μ * norm2 (scaledSlackDir a x d) ^ 2 ≤ -3 * model f a μ x d := by
          nlinarith [sq_nonneg η]
        have hgrad_np : ⟪gradient (barrier f a μ) x, d⟫_ℝ ≤ 0 :=
          model_inner_grad_nonpos f a μ r x d hstep.1.1 hstep.1.2
        have hscale : model f a μ x (α • d) ≤ α ^ 2 * model f a μ x d :=
          model_smul_le_sq f a μ α x d (le_of_lt hα_pos) hα_le_one hgrad_np
        have hα2_le : α ^ 2 * model f a μ x d ≤ -(η ^ 2 * μ) / 3 := by
          rw [hα_eq, div_pow]
          have hs2_pos : 0 < norm2 (scaledSlackDir a x d) ^ 2 := sq_pos_of_pos hs_pos
          rw [div_mul_eq_mul_div, div_le_iff₀ hs2_pos]
          have h3 : η ^ 2 * (μ * norm2 (scaledSlackDir a x d) ^ 2) ≤ η ^ 2 * (-3 * model f a μ x d) :=
            mul_le_mul_of_nonneg_left hmul_s3 (sq_nonneg η)
          linarith
        exact le_trans (le_trans hscale hα2_le) (le_max_right _ _)
    -- Part 2: Apply Lemma 5 to α • d with κ = (21 / 20) * η
    set κ : ℝ := 21 / 20 * η
    have hκ_pos : 0 < κ := by positivity
    have hκ_le : κ ≤ 1 / 4 := by unfold κ; linarith
    have hαd_le_r : ‖α • d‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
      calc α * ‖d‖ ≤ 1 * r := mul_le_mul hα_le_one hd_le_r (norm_nonneg d) zero_le_one
        _ = r := one_mul r
    have hαd_sq : ‖α • d‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hαd_le_r 2
    have h8 : norm2 (scaledSlackDir a x (α • d)) + L₁ * ‖α • d‖ ^ 2 * norm2 y / μ ≤ κ := by
      rw [norm2_scaledSlackDir_smul a x d α (le_of_lt hα_pos)]
      have ht2 : L₁ * ‖α • d‖ ^ 2 * norm2 y / μ ≤ η ^ 2 / 4 := by
        have hny2 : norm2 y ≤ 1 + norm1 y := le_trans (norm2_le_norm1 y) (by linarith)
        have hnum : L₁ * ‖α • d‖ ^ 2 * norm2 y ≤ L₁ * r ^ 2 * (1 + norm1 y) := by
          have h1 : L₁ * ‖α • d‖ ^ 2 ≤ L₁ * r ^ 2 :=
            mul_le_mul_of_nonneg_left hαd_sq (le_of_lt hL₁)
          exact mul_le_mul h1 hny2 (Real.sqrt_nonneg _) (by positivity)
        have hdiv : L₁ * ‖α • d‖ ^ 2 * norm2 y / μ ≤ L₁ * r ^ 2 * (1 + norm1 y) / μ :=
          div_le_div_of_nonneg_right hnum (le_of_lt hμ)
        have heq : L₁ * r ^ 2 * (1 + norm1 y) / μ = η ^ 2 / 4 := by
          rw [hr_sq]
          field_simp [ne_of_gt hμ, ne_of_gt hL₁, ne_of_gt hden_pos]
        linarith
      unfold κ
      nlinarith
    have h5 := TrustIPM.lemma_5 hn hm f a L₁ L₂ μ κ x (α • d) hA1 hμ hx hκ_pos hκ_le h8
    have hxp_eq : xp = x + α • d := hstep.2.1
    rw [hxp_eq]
    refine ⟨h5.1, ?_⟩
    -- Bound the 3 error terms from Lemma 5 by (7 / 3) * μ * η ^ 3
    have hL2_le : L₂ ≤ Real.sqrt (L₁ ^ 3 / μ) := by
      have h1 : L₂ ^ 2 ≤ L₁ ^ 3 / μ := by
        have h3 := hA3.2.2.2
        have hden : 0 < L₁ ^ 3 := pow_pos hL₁ 3
        have hmul : L₂ ^ 2 * μ ≤ L₁ ^ 3 := (div_le_one hden).mp h3
        exact (le_div_iff₀ hμ).mpr hmul
      rw [← Real.sqrt_sq (le_of_lt hL₂)]
      exact Real.sqrt_le_sqrt h1
    have hterm1 : L₂ / 6 * (1 + 2 * norm1 y) * ‖α • d‖ ^ 3 ≤ 1 / 24 * μ * η ^ 3 := by
      have hcube : ‖α • d‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hαd_le_r 3
      have hr_cube : r ^ 3 = (η ^ 3 / 8) * (μ / (L₁ * (1 + norm1 y))) *
          Real.sqrt (μ / (L₁ * (1 + norm1 y))) := by
        have h1 : r ^ 3 = r ^ 2 * r := by ring
        rw [h1, hr_sq]
        change η ^ 2 * μ / (4 * (L₁ * (1 + norm1 y))) *
          (η / 2 * Real.sqrt (μ / (L₁ * (1 + norm1 y)))) = _
        field_simp [ne_of_gt hden_pos]; ring
      have hprod_sqrt : Real.sqrt (L₁ ^ 3 / μ) * Real.sqrt (μ / (L₁ * (1 + norm1 y))) ≤ L₁ := by
        rw [← Real.sqrt_mul (by positivity)]
        have hsimp : (L₁ ^ 3 / μ) * (μ / (L₁ * (1 + norm1 y))) = L₁ ^ 2 / (1 + norm1 y) := by
          field_simp [ne_of_gt hμ, ne_of_gt hL₁, ne_of_gt hden_pos]
        rw [hsimp]
        have hle1 : L₁ ^ 2 / (1 + norm1 y) ≤ L₁ ^ 2 := by
          exact div_le_self (sq_nonneg L₁) (by linarith)
        calc Real.sqrt (L₁ ^ 2 / (1 + norm1 y))
            ≤ Real.sqrt (L₁ ^ 2) := Real.sqrt_le_sqrt hle1
          _ = L₁ := Real.sqrt_sq (le_of_lt hL₁)
      have h1 : L₂ / 6 * (1 + 2 * norm1 y) * ‖α • d‖ ^ 3 ≤
          Real.sqrt (L₁ ^ 3 / μ) / 6 * (2 * (1 + norm1 y)) * r ^ 3 := by
        have ha : L₂ / 6 * (1 + 2 * norm1 y) ≤ Real.sqrt (L₁ ^ 3 / μ) / 6 * (2 * (1 + norm1 y)) := by
          have hb : L₂ / 6 ≤ Real.sqrt (L₁ ^ 3 / μ) / 6 := div_le_div_of_nonneg_right hL2_le (by norm_num)
          have hc : 1 + 2 * norm1 y ≤ 2 * (1 + norm1 y) := by linarith
          exact mul_le_mul hb hc (by linarith) (by positivity)
        exact mul_le_mul ha hcube (by positivity) (by positivity)
      rw [hr_cube] at h1
      have h2 : Real.sqrt (L₁ ^ 3 / μ) / 6 * (2 * (1 + norm1 y)) *
          ((η ^ 3 / 8) * (μ / (L₁ * (1 + norm1 y))) * Real.sqrt (μ / (L₁ * (1 + norm1 y)))) =
          (Real.sqrt (L₁ ^ 3 / μ) * Real.sqrt (μ / (L₁ * (1 + norm1 y)))) *
            ((1 / 24) * (μ * η ^ 3 / L₁)) := by
        field_simp [ne_of_gt hL₁, ne_of_gt hden_pos]
        ring
      have h3 : (Real.sqrt (L₁ ^ 3 / μ) * Real.sqrt (μ / (L₁ * (1 + norm1 y)))) *
          ((1 / 24) * (μ * η ^ 3 / L₁)) ≤ L₁ * ((1 / 24) * (μ * η ^ 3 / L₁)) :=
        mul_le_mul_of_nonneg_right hprod_sqrt (by positivity)
      have h4 : L₁ * ((1 / 24) * (μ * η ^ 3 / L₁)) = 1 / 24 * μ * η ^ 3 := by
        field_simp [ne_of_gt hL₁]
      linarith
    have hterm2 : 4 / 3 * L₁ * ‖α • d‖ ^ 2 * norm1 y * κ ≤ 7 / 20 * μ * η ^ 3 := by
      have h1 : 4 / 3 * L₁ * ‖α • d‖ ^ 2 * norm1 y * κ ≤
          4 / 3 * L₁ * r ^ 2 * (1 + norm1 y) * κ := by
        have ha : 4 / 3 * L₁ * ‖α • d‖ ^ 2 ≤ 4 / 3 * L₁ * r ^ 2 :=
          mul_le_mul_of_nonneg_left hαd_sq (by positivity)
        have hb : 4 / 3 * L₁ * ‖α • d‖ ^ 2 * norm1 y ≤ 4 / 3 * L₁ * r ^ 2 * (1 + norm1 y) :=
          mul_le_mul ha (by linarith) hny_nn (by positivity)
        exact mul_le_mul_of_nonneg_right hb (le_of_lt hκ_pos)
      have h2 : 4 / 3 * L₁ * r ^ 2 * (1 + norm1 y) * κ = 7 / 20 * μ * η ^ 3 := by
        rw [hr_sq]
        unfold κ
        field_simp [ne_of_gt hL₁, ne_of_gt hden_pos]
        ring
      linarith
    have hterm3 : 5 / 3 * μ * κ ^ 3 = 3087 / 1600 * μ * η ^ 3 := by
      unfold κ; ring
    have herr : |barrier f a μ x + model f a μ x (α • d) - barrier f a μ (x + α • d)| ≤
        7 / 3 * μ * η ^ 3 := by
      have hμ_η3_pos : 0 < μ * η ^ 3 := by positivity
      linarith [h5.2, hterm1, hterm2, hterm3]
    have hdiff : barrier f a μ (x + α • d) - barrier f a μ x ≤
        model f a μ x (α • d) + 7 / 3 * μ * η ^ 3 := by
      linarith [(abs_le.mp herr).1]
    linarith [hpred, hdiff]
