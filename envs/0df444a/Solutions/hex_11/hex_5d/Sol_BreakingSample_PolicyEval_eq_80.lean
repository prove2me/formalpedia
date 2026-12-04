-- Prove2me | solution 1 for BreakingSample.PolicyEval.eq_80
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:27:25.310246+00:00
-- url     : https://prove2.me/submissions/c4ae9fa2-f2e9-45c0-abf4-e4367d66af8c

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_f8.hex_69.Def_BreakingSample_Perturbed_Model

namespace BreakingSampleAux

open FoundationsML.ReinforcementLearning BreakingSample.Perturbed

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem indTrans (P : S → A → S → ℝ) (π : S → A) (s s' : S) :
    InducedTransition (detPolicy π) P s s' = policyMatrix P π s s' := by
  unfold InducedTransition detPolicy policyMatrix
  simp

theorem indRew (r : S → A → ℝ) (π : S → A) (s : S) :
    InducedReward (detPolicy π) r s = policyReward r π s := by
  unfold InducedReward detPolicy policyReward
  simp

theorem occ (P : S → A → S → ℝ) (π : S → A) (s : S) :
    ∀ (t : ℕ) (s' : S), OccupationDist (detPolicy π) P s t s' = (policyMatrix P π ^ t) s s'
  | 0, s' => by
      show (if s' = s then (1 : ℝ) else 0) = _
      rw [pow_zero, Matrix.one_apply]
      by_cases h : s' = s
      · subst h; simp
      · simp [h, Ne.symm h]
  | t + 1, s' => by
      show (∑ x, OccupationDist (detPolicy π) P s t x * InducedTransition (detPolicy π) P x s') = _
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ => by rw [occ P π s t x, indTrans]

theorem value_eq (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : S → A) (s : S) :
    value P r γ π s =
      ∑' t : ℕ, γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r π)) s := by
  unfold value PolicyValue
  congr 1
  funext t
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun x _ => by rw [occ, indRew]

theorem stoch (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A) :
    ∀ t : ℕ, (∀ s s', 0 ≤ (policyMatrix P π ^ t) s s') ∧
      ∀ s, ∑ s', (policyMatrix P π ^ t) s s' = 1
  | 0 => by
      refine ⟨fun s s' => ?_, fun s => ?_⟩
      · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      · simp [Matrix.one_apply]
  | t + 1 => by
      obtain ⟨h0, h1⟩ := stoch P hP π t
      refine ⟨fun s s' => ?_, fun s => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (h0 s x) ((hP x (π x)).1 s')
      · simp only [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        have : ∀ x, ∑ s', (policyMatrix P π ^ t) s x * policyMatrix P π x s' =
            (policyMatrix P π ^ t) s x := fun x => by
          rw [← Finset.mul_sum]
          have := (hP x (π x)).2
          unfold policyMatrix
          rw [this, mul_one]
        simp only [this]
        exact h1 s

theorem mv_bound (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A) (v : S → ℝ) (B : ℝ)
    (hv : ∀ x, |v x| ≤ B) (t : ℕ) (s : S) :
    |(Matrix.mulVec (policyMatrix P π ^ t) v) s| ≤ B := by
  obtain ⟨h0, h1⟩ := stoch P hP π t
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ x, (policyMatrix P π ^ t) s x * v x|
      ≤ ∑ x, |(policyMatrix P π ^ t) s x * v x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (policyMatrix P π ^ t) s x * B := Finset.sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (h0 s x)]
        exact mul_le_mul_of_nonneg_left (hv x) (h0 s x)
    _ = B := by rw [← Finset.sum_mul, h1 s, one_mul]

theorem summ (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (v : S → ℝ) (s : S) :
    Summable fun t : ℕ => γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) v) s := by
  have hB : ∀ x, |v x| ≤ ∑ y, |v y| := fun x =>
    Finset.single_le_sum (f := fun y => |v y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (∑ y, |v y|))
    fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  exact mul_le_mul_of_nonneg_left (mv_bound P hP π v _ hB t s) (pow_nonneg hγ₀ t)

theorem val_diff (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r r' : S → A → ℝ) (D : ℝ) (hD : ∀ s a, |r s a - r' s a| ≤ D) (π : S → A)
    (s : S) : |value P r γ π s - value P r' γ π s| ≤ D / (1 - γ) := by
  rw [value_eq, value_eq, ← Summable.tsum_sub (summ P hP γ hγ₀ hγ₁ π _ s)
    (summ P hP γ hγ₀ hγ₁ π _ s)]
  have hs : HasSum (fun t : ℕ => γ ^ t * D) (D / (1 - γ)) := by
    have := (hasSum_geometric_of_lt_one hγ₀ hγ₁).mul_right D
    rwa [inv_mul_eq_div] at this
  have := tsum_of_norm_bounded hs (f := fun t : ℕ =>
    γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r π)) s -
      γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r' π)) s) (fun t => by
    rw [← mul_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hγ₀ t)]
    exact mul_le_mul_of_nonneg_left (mv_bound P hP π _ D (fun x => hD x (π x)) t s)
      (pow_nonneg hγ₀ t))
  rwa [Real.norm_eq_abs] at this

theorem opt_diff [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r r' : S → A → ℝ) (D : ℝ) (hD : ∀ s a, |r s a - r' s a| ≤ D)
    (s : S) : |optValue P r γ s - optValue P r' γ s| ≤ D / (1 - γ) := by
  unfold optValue
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro π _
    have h := (abs_sub_le_iff.mp (val_diff P hP γ hγ₀ hγ₁ r r' D hD π s)).1
    have h2 := Finset.le_sup' (fun π : S → A => value P r' γ π s) (Finset.mem_univ π)
    linarith
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro π _
    have h := (abs_sub_le_iff.mp (val_diff P hP γ hγ₀ hγ₁ r r' D hD π s)).2
    have h2 := Finset.le_sup' (fun π : S → A => value P r γ π s) (Finset.mem_univ π)
    linarith

end BreakingSampleAux

namespace BreakingSampleAux

open FoundationsML.ReinforcementLearning BreakingSample.Perturbed

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem bell (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) (s : S) :
    value P r γ π s = r s (π s) + γ * ∑ x, P s (π s) x * value P r γ π x := by
  have hsum := summ P hP γ hγ₀ hγ₁ π (policyReward r π)
  rw [value_eq, (hsum s).tsum_eq_zero_add]
  have h0 : γ ^ 0 * (Matrix.mulVec (policyMatrix P π ^ 0) (policyReward r π)) s = r s (π s) := by
    simp [policyReward]
  rw [h0]
  congr 1
  have hstep : ∀ t : ℕ, γ ^ (t + 1) * (Matrix.mulVec (policyMatrix P π ^ (t + 1))
      (policyReward r π)) s =
      ∑ x, γ * (P s (π s) x *
        (γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r π)) x)) := by
    intro t
    rw [pow_succ' (policyMatrix P π), ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by unfold policyMatrix; ring
  simp only [hstep]
  rw [Summable.tsum_finsetSum (fun x _ => ((hsum x).mul_left _).mul_left _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tsum_mul_left, tsum_mul_left, value_eq]

end BreakingSampleAux

namespace BreakingSampleAux

open Matrix

variable {S : Type} [Fintype S] [DecidableEq S]

theorem cmpM (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : S → ℝ) (h : ∀ s, γ * (M *ᵥ x) s ≤ x s) : ∀ s, 0 ≤ x s := by
  intro s
  haveI : Nonempty S := ⟨s⟩
  obtain ⟨s₀, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have h2 : x s₀ ≤ (M *ᵥ x) s₀ := by
    simp only [Matrix.mulVec, dotProduct]
    calc x s₀ = ∑ y, M s₀ y * x s₀ := by rw [← Finset.sum_mul, h1 s₀, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hmin y (Finset.mem_univ y)) (h0 s₀ y)
  have h3 : γ * x s₀ ≤ x s₀ := le_trans (mul_le_mul_of_nonneg_left h2 hγ₀) (h s₀)
  have h4 : 0 ≤ x s₀ := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  exact le_trans h4 (hmin s (Finset.mem_univ s))

theorem Aapp (M : Matrix S S ℝ) (γ : ℝ) (x : S → ℝ) (s : S) :
    ((1 - γ • M) *ᵥ x) s = x s - γ * (M *ᵥ x) s := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]

theorem detU (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : IsUnit (1 - γ • M).det := by
  have hinj0 : ∀ x : S → ℝ, (1 - γ • M) *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hp := cmpM M h0 h1 γ hγ₀ hγ₁ x (fun s => by
      have := congrFun hx s
      rw [Aapp, Pi.zero_apply] at this
      linarith)
    have hn := cmpM M h0 h1 γ hγ₀ hγ₁ (-x) (fun s => by
      have := congrFun hx s
      rw [Aapp, Pi.zero_apply] at this
      rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply]
      linarith)
    funext s
    have := hn s
    rw [Pi.neg_apply] at this
    rw [Pi.zero_apply]
    exact le_antisymm (by linarith) (hp s)
  have hinj : Function.Injective (1 - γ • M).mulVec := by
    intro x y hxy
    exact sub_eq_zero.mp (hinj0 (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

theorem l11c (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1)
    (ρ : S → ℝ) (hρ : ∀ s, 0 ≤ ρ s) (γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ‖(1 - γ • M)⁻¹ *ᵥ (fun s => Real.sqrt (∑ y, M s y * ((1 - γ • M)⁻¹ *ᵥ ρ) y ^ 2 -
        (∑ y, M s y * ((1 - γ • M)⁻¹ *ᵥ ρ) y) ^ 2))‖ ≤
      ‖(1 - γ • M)⁻¹ *ᵥ ρ‖ / (γ * Real.sqrt (1 - γ)) := by
  have hdet := detU M h0 h1 γ hγ₀.le hγ₁
  have AR : ∀ v : S → ℝ, (1 - γ • M) *ᵥ ((1 - γ • M)⁻¹ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have RA : ∀ v : S → ℝ, (1 - γ • M)⁻¹ *ᵥ ((1 - γ • M) *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have Rpos : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∀ s, 0 ≤ ((1 - γ • M)⁻¹ *ᵥ v) s := fun v hv =>
    cmpM M h0 h1 γ hγ₀.le hγ₁ _ (fun s => by
      have := congrFun (AR v) s
      rw [Aapp] at this
      linarith [hv s])
  have Rmono : ∀ v w : S → ℝ, (∀ s, v s ≤ w s) →
      ∀ s, ((1 - γ • M)⁻¹ *ᵥ v) s ≤ ((1 - γ • M)⁻¹ *ᵥ w) s := fun v w hvw s => by
    have := Rpos (w - v) (fun s => by rw [Pi.sub_apply]; linarith [hvw s]) s
    rw [Matrix.mulVec_sub, Pi.sub_apply] at this
    linarith
  have hq : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr (by linarith)
  have hq2 : 1 - γ = Real.sqrt (1 - γ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  generalize hV : (1 - γ • M)⁻¹ *ᵥ ρ = V
  have hVpos : ∀ s, 0 ≤ V s := fun s => by rw [← hV]; exact Rpos ρ hρ s
  have hB0 : 0 ≤ ‖V‖ := norm_nonneg V
  have hVB : ∀ s, V s ≤ ‖V‖ := fun s =>
    (le_abs_self _).trans ((Real.norm_eq_abs (V s)) ▸ norm_le_pi_norm V s)
  have hVeq : ∀ s, V s - γ * (M *ᵥ V) s = ρ s := fun s => by
    have := congrFun (AR ρ) s
    rwa [Aapp, hV] at this
  have hvar0 : ∀ s, 0 ≤ ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2 := by
    intro s
    have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := Finset.univ) (w := fun y => M s y)
      (p := V) (fun y _ => h0 s y) (h1 s) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    linarith
  have hR1 : (1 - γ • M)⁻¹ *ᵥ (fun _ : S => (1 : ℝ)) = fun _ => 1 / (1 - γ) := by
    have : (1 - γ • M) *ᵥ (fun _ : S => 1 / (1 - γ)) = fun _ => (1 : ℝ) := by
      funext s
      rw [Aapp]
      have : (M *ᵥ fun _ : S => 1 / (1 - γ)) s = 1 / (1 - γ) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_mul, h1 s, one_mul]
      rw [this]
      have : (1 : ℝ) - γ ≠ 0 := by linarith
      field_simp
    rw [← this, RA]
  have hRvar : ∀ s, ((1 - γ • M)⁻¹ *ᵥ
      (fun s => ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2)) s ≤ ‖V‖ ^ 2 / γ ^ 2 := by
    intro s
    have hU : ∀ s, ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2 ≤
        (((1 / γ ^ 2) • ((2 * ‖V‖) • ρ - (1 - γ • M) *ᵥ (fun y => V y ^ 2)) : S → ℝ)) s := by
      intro s
      rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Aapp, smul_eq_mul, smul_eq_mul]
      have e := hVeq s
      simp only [Matrix.mulVec, dotProduct] at e ⊢
      have hm2 : 0 ≤ ∑ y, M s y * V y ^ 2 :=
        Finset.sum_nonneg fun y _ => mul_nonneg (h0 s y) (sq_nonneg _)
      set m1 := ∑ y, M s y * V y
      set m2 := ∑ y, M s y * V y ^ 2
      have e1 : γ ^ 2 * m1 ^ 2 = (V s - ρ s) ^ 2 := by
        have : γ * m1 = V s - ρ s := by linarith
        rw [← this]; ring
      have e2 : γ ^ 2 * m2 ≤ γ * m2 := by
        nlinarith [mul_nonneg (mul_nonneg hγ₀.le (by linarith : (0 : ℝ) ≤ 1 - γ)) hm2]
      have e3 : 2 * V s * ρ s ≤ 2 * ‖V‖ * ρ s := by nlinarith [hVB s, hρ s]
      have e4 : 0 ≤ ρ s ^ 2 := sq_nonneg _
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h := Rmono _ _ hU s
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, RA, hV, Pi.smul_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
    have : 1 / γ ^ 2 * (2 * ‖V‖ * V s - V s ^ 2) ≤ ‖V‖ ^ 2 / γ ^ 2 := by
      rw [one_div, inv_mul_eq_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (‖V‖ - V s)]
    linarith
  have hc : ∀ c : ℝ, 0 < c → ∀ s, ((1 - γ • M)⁻¹ *ᵥ
      (fun s => Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2))) s ≤
      ‖V‖ ^ 2 / (2 * c * γ ^ 2) + c / (2 * (1 - γ)) := by
    intro c hc s
    have hamgm : ∀ s, Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2) ≤
        (((1 / (2 * c)) • (fun s => ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2) +
          (c / 2) • (fun _ : S => (1 : ℝ)) : S → ℝ)) s := by
      intro s
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_one]
      have hx := Real.sq_sqrt (hvar0 s)
      obtain ⟨x, hxd⟩ : ∃ x, x = Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2) :=
        ⟨_, rfl⟩
      rw [← hxd] at hx ⊢
      have h2 : 0 ≤ (x - c) ^ 2 / (2 * c) := by positivity
      have e : (x - c) ^ 2 / (2 * c) = 1 / (2 * c) * x ^ 2 + c / 2 - x := by
        field_simp
        ring
      rw [hx] at e
      linarith
    have h := Rmono _ _ hamgm s
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hR1, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
    have h3 : 1 / (2 * c) * ((1 - γ • M)⁻¹ *ᵥ
        (fun s => ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2)) s ≤
        ‖V‖ ^ 2 / (2 * c * γ ^ 2) := by
      calc _ ≤ 1 / (2 * c) * (‖V‖ ^ 2 / γ ^ 2) :=
            mul_le_mul_of_nonneg_left (hRvar s) (by positivity)
        _ = _ := by field_simp
    have h4 : c / 2 * (1 / (1 - γ)) = c / (2 * (1 - γ)) := by
      have : (1 : ℝ) - γ ≠ 0 := by linarith
      field_simp
    linarith
  have hpos : 0 ≤ ‖V‖ / (γ * Real.sqrt (1 - γ)) := by positivity
  rw [pi_norm_le_iff_of_nonneg hpos]
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (Rpos _ (fun _ => Real.sqrt_nonneg _) s)]
  rcases hB0.eq_or_lt with hB | hB
  · rw [← hB, zero_div]
    by_contra hcon
    push_neg at hcon
    have := hc ((1 - γ) * ((1 - γ • M)⁻¹ *ᵥ
      (fun s => Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2))) s)
      (mul_pos (by linarith) hcon) s
    rw [← hB] at this
    have h5 : (1 - γ) * ((1 - γ • M)⁻¹ *ᵥ
        (fun s => Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2))) s /
        (2 * (1 - γ)) = ((1 - γ • M)⁻¹ *ᵥ
        (fun s => Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2))) s / 2 := by
      have : (1 : ℝ) - γ ≠ 0 := by linarith
      field_simp
    rw [h5] at this
    simp at this
    linarith
  · have := hc (‖V‖ * Real.sqrt (1 - γ) / γ) (by positivity) s
    have e : ‖V‖ ^ 2 / (2 * (‖V‖ * Real.sqrt (1 - γ) / γ) * γ ^ 2) +
        ‖V‖ * Real.sqrt (1 - γ) / γ / (2 * (1 - γ)) = ‖V‖ / (γ * Real.sqrt (1 - γ)) := by
      rw [hq2, Real.sqrt_sq hq.le]
      field_simp
      ring
    rw [e] at this
    exact this

theorem res_unique (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (V ρ : S → ℝ) (h : ∀ s, V s - γ * (M *ᵥ V) s = ρ s) :
    (1 - γ • M)⁻¹ *ᵥ ρ = V := by
  have hdet := detU M h0 h1 γ hγ₀ hγ₁
  have : (1 - γ • M) *ᵥ V = ρ := funext fun s => by rw [Aapp]; exact h s
  rw [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem res_bound (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : S → ℝ) (c : ℝ) (hρ0 : ∀ s, 0 ≤ ρ s) (hρc : ∀ s, ρ s ≤ c) :
    ∀ s, 0 ≤ ((1 - γ • M)⁻¹ *ᵥ ρ) s ∧ ((1 - γ • M)⁻¹ *ᵥ ρ) s ≤ c / (1 - γ) := by
  have hdet := detU M h0 h1 γ hγ₀ hγ₁
  have AR : (1 - γ • M) *ᵥ ((1 - γ • M)⁻¹ *ᵥ ρ) = ρ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hne : (1 : ℝ) - γ ≠ 0 := by linarith
  have hp := cmpM M h0 h1 γ hγ₀ hγ₁ ((1 - γ • M)⁻¹ *ᵥ ρ) (fun s => by
    have := congrFun AR s
    rw [Aapp] at this
    linarith [hρ0 s])
  have hu := cmpM M h0 h1 γ hγ₀ hγ₁ (fun s => c / (1 - γ) - ((1 - γ • M)⁻¹ *ᵥ ρ) s) (fun s => by
    have := congrFun AR s
    rw [Aapp] at this
    have e : (M *ᵥ fun s => c / (1 - γ) - ((1 - γ • M)⁻¹ *ᵥ ρ) s) s =
        c / (1 - γ) - (M *ᵥ ((1 - γ • M)⁻¹ *ᵥ ρ)) s := by
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, h1 s, one_mul]
    rw [e]
    have e2 : c / (1 - γ) - γ * (c / (1 - γ)) = c := by field_simp
    linarith [hρc s])
  exact fun s => ⟨hp s, by linarith [hu s]⟩

end BreakingSampleAux

namespace BreakingSampleAux

open Matrix

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def sig (M : Matrix S S ℝ) (V : S → ℝ) : S → ℝ :=
  fun s => Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2)

theorem ARm (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v : S → ℝ) : (1 - γ • M) *ᵥ ((1 - γ • M)⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (detU M h0 h1 γ hγ₀ hγ₁), Matrix.one_mulVec]

theorem RAm (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v : S → ℝ) : (1 - γ • M)⁻¹ *ᵥ ((1 - γ • M) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (detU M h0 h1 γ hγ₀ hγ₁), Matrix.one_mulVec]

theorem Rposm (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v : S → ℝ) (hv : ∀ s, 0 ≤ v s) :
    ∀ s, 0 ≤ ((1 - γ • M)⁻¹ *ᵥ v) s :=
  cmpM M h0 h1 γ hγ₀ hγ₁ ((1 - γ • M)⁻¹ *ᵥ v) (fun s => by
    have := congrFun (ARm M h0 h1 γ hγ₀ hγ₁ v) s
    rw [Aapp] at this
    linarith [hv s])

theorem Rmonom (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v w : S → ℝ) (hvw : ∀ s, v s ≤ w s) :
    ∀ s, ((1 - γ • M)⁻¹ *ᵥ v) s ≤ ((1 - γ • M)⁻¹ *ᵥ w) s := fun s => by
  have := Rposm M h0 h1 γ hγ₀ hγ₁ (w - v) (fun s => by rw [Pi.sub_apply]; linarith [hvw s]) s
  rw [Matrix.mulVec_sub, Pi.sub_apply] at this
  linarith

theorem Rconst (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ) :
    (1 - γ • M)⁻¹ *ᵥ (fun _ : S => c) = fun _ => c / (1 - γ) := by
  have : (1 - γ • M) *ᵥ (fun _ : S => c / (1 - γ)) = fun _ => c := by
    funext s
    rw [Aapp]
    have : (M *ᵥ fun _ : S => c / (1 - γ)) s = c / (1 - γ) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_mul, h1 s, one_mul]
    rw [this]
    have : (1 : ℝ) - γ ≠ 0 := by linarith
    field_simp
  rw [← this, RAm M h0 h1 γ hγ₀ hγ₁]

theorem Rabs (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v w : S → ℝ) (h : ∀ s, |v s| ≤ w s) :
    ∀ s, |((1 - γ • M)⁻¹ *ᵥ v) s| ≤ ((1 - γ • M)⁻¹ *ᵥ w) s := fun s => by
  rw [abs_le]
  constructor
  · have := Rmonom M h0 h1 γ hγ₀ hγ₁ (-w) v (fun s => by
      rw [Pi.neg_apply]; linarith [(abs_le.mp (h s)).1]) s
    rw [Matrix.mulVec_neg, Pi.neg_apply] at this
    exact this
  · exact Rmonom M h0 h1 γ hγ₀ hγ₁ v w (fun s => (abs_le.mp (h s)).2) s

theorem Rdiff (M Mh : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1)
    (g0 : ∀ s y, 0 ≤ Mh s y) (g1 : ∀ s, ∑ y, Mh s y = 1) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (v : S → ℝ) :
    (1 - γ • Mh)⁻¹ *ᵥ v = (1 - γ • M)⁻¹ *ᵥ v +
      γ • ((1 - γ • Mh)⁻¹ *ᵥ ((Mh - M) *ᵥ ((1 - γ • M)⁻¹ *ᵥ v))) := by
  have hA : (1 - γ • Mh) = (1 - γ • M) - γ • (Mh - M) := by rw [smul_sub]; abel
  have e1 : (1 - γ • Mh) *ᵥ ((1 - γ • M)⁻¹ *ᵥ v) =
      v - γ • ((Mh - M) *ᵥ ((1 - γ • M)⁻¹ *ᵥ v)) := by
    rw [hA, Matrix.sub_mulVec, ARm M h0 h1 γ hγ₀ hγ₁, Matrix.smul_mulVec]
  have e2 : (1 - γ • Mh) *ᵥ ((1 - γ • M)⁻¹ *ᵥ v +
      γ • ((1 - γ • Mh)⁻¹ *ᵥ ((Mh - M) *ᵥ ((1 - γ • M)⁻¹ *ᵥ v)))) = v := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ARm Mh g0 g1 γ hγ₀ hγ₁, e1, sub_add_cancel]
  rw [← e2, RAm Mh g0 g1 γ hγ₀ hγ₁, e2]

theorem sig_le (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1)
    (V : S → ℝ) (s : S) : sig M V s ≤ ‖V‖ := by
  unfold sig
  rw [Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  have : ∑ y, M s y * V y ^ 2 ≤ ‖V‖ ^ 2 := by
    calc ∑ y, M s y * V y ^ 2 ≤ ∑ y, M s y * ‖V‖ ^ 2 := Finset.sum_le_sum fun y _ => by
          apply mul_le_mul_of_nonneg_left _ (h0 s y)
          have := norm_le_pi_norm V y
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs (V y)]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = ‖V‖ ^ 2 := by rw [← Finset.sum_mul, h1 s, one_mul]
  nlinarith [sq_nonneg (∑ y, M s y * V y)]

theorem sig_nonneg (M : Matrix S S ℝ) (V : S → ℝ) (s : S) : 0 ≤ sig M V s := Real.sqrt_nonneg _

end BreakingSampleAux

namespace BreakingSampleAux

open Matrix

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def kap (γ : ℝ) : ℝ := 1 / (γ * Real.sqrt (1 - γ))
noncomputable def gg (γ : ℝ) : ℝ := γ / Real.sqrt (1 - γ)
noncomputable def xx (γ β N : ℝ) : ℝ := β / (N * (1 - γ))

theorem numA (γ β N : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hβ : 0 < β) (hNp : 0 < N)
    (hN : 16 * Real.exp 1 ^ 2 * β / (1 - γ) ≤ N) :
    0 ≤ xx γ β N ∧ xx γ β N ≤ 1 / 64 ∧ Real.sqrt (xx γ β N) ≤ 1 / 8 ∧
      Real.sqrt (xx γ β N) ≤ Real.exp (-1) ∧
      γ * Real.sqrt (β / N) * kap γ = Real.sqrt (xx γ β N) ∧
      kap γ * gg γ = 1 / (1 - γ) ∧ 0 < kap γ ∧ 0 ≤ gg γ := by
  have h1γ : 0 < 1 - γ := by linarith
  have hq0 : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ
  have hq0sq : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt h1γ.le
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hx0 : 0 ≤ xx γ β N := by unfold xx; positivity
  have hxle : xx γ β N ≤ 1 / (16 * Real.exp 1 ^ 2) := by
    unfold xx
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ h1γ] at hN
    linarith
  have hqle : Real.sqrt (xx γ β N) ≤ 1 / (4 * Real.exp 1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, le_trans hxle (le_of_eq ?_)⟩
    field_simp
    ring
  refine ⟨hx0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans hxle ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · refine le_trans hqle ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [Real.exp_neg]
    refine le_trans hqle ?_
    rw [one_div]
    apply inv_anti₀ (Real.exp_pos 1)
    linarith [Real.exp_pos 1]
  · unfold kap xx
    have : β / (N * (1 - γ)) = β / N / (1 - γ) := by rw [div_div]
    rw [this, Real.sqrt_div (show 0 ≤ β / N by positivity) (1 - γ)]
    generalize Real.sqrt (β / N) = a
    generalize Real.sqrt (1 - γ) = b at hq0
    field_simp
  · unfold kap gg
    have h' := hq0sq
    generalize Real.sqrt (1 - γ) = b at hq0 h' ⊢
    rw [← h']
    field_simp
  · unfold kap; positivity
  · unfold gg; positivity

theorem numB (γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (q : ℝ) (hqn : 0 ≤ q)
    (hqe : q ≤ Real.exp (-1)) :
    1 ≤ ⌊Real.log (Real.exp 1 / (1 - γ))⌋₊ ∧
      ((⌊Real.log (Real.exp 1 / (1 - γ))⌋₊ : ℕ) : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) ∧
      q ^ ⌊Real.log (Real.exp 1 / (1 - γ))⌋₊ * gg γ ≤ 1 := by
  have h1γ : 0 < 1 - γ := by linarith
  have hq0 : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ
  have hq0sq : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt h1γ.le
  obtain ⟨T, hT⟩ : ∃ T, T = Real.log (Real.exp 1 / (1 - γ)) := ⟨_, rfl⟩
  rw [← hT]
  have hTeq : T = 1 - Real.log (1 - γ) := by
    rw [hT, Real.log_div (Real.exp_ne_zero 1) h1γ.ne', Real.log_exp]
  have hlog : Real.log (1 - γ) ≤ 0 := Real.log_nonpos h1γ.le (by linarith)
  have hT1 : 1 ≤ T := by linarith
  have hLT : ((⌊T⌋₊ : ℕ) : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hLgt : T - 1 < ((⌊T⌋₊ : ℕ) : ℝ) := by linarith [Nat.lt_floor_add_one T]
  refine ⟨Nat.le_floor (by simpa using hT1), hLT, ?_⟩
  have e2 : q ^ ⌊T⌋₊ ≤ Real.exp (-((⌊T⌋₊ : ℕ) : ℝ)) := by
    calc q ^ ⌊T⌋₊ ≤ Real.exp (-1) ^ ⌊T⌋₊ := pow_le_pow_left₀ hqn hqe _
      _ = Real.exp (-((⌊T⌋₊ : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have e3 : Real.exp (-((⌊T⌋₊ : ℕ) : ℝ)) ≤ 1 - γ := by
    have : -((⌊T⌋₊ : ℕ) : ℝ) ≤ Real.log (1 - γ) := by linarith
    calc Real.exp (-((⌊T⌋₊ : ℕ) : ℝ)) ≤ Real.exp (Real.log (1 - γ)) := Real.exp_le_exp.mpr this
      _ = 1 - γ := Real.exp_log h1γ
  have hg0 : 0 ≤ gg γ := by unfold gg; positivity
  have hq01 : Real.sqrt (1 - γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  calc q ^ ⌊T⌋₊ * gg γ ≤ (1 - γ) * gg γ := mul_le_mul_of_nonneg_right (le_trans e2 e3) hg0
    _ = γ * Real.sqrt (1 - γ) := by
        unfold gg
        have h' := hq0sq
        generalize Real.sqrt (1 - γ) = b at hq0 h' ⊢
        rw [← h']
        field_simp
    _ ≤ 1 := by nlinarith

structure Hyp (M Mh : Matrix S S ℝ) (ρ : S → ℝ) (γ β N : ℝ) (Vs : ℕ → S → ℝ) : Prop where
  h0 : ∀ s y, 0 ≤ M s y
  h1 : ∀ s, ∑ y, M s y = 1
  g0 : ∀ s y, 0 ≤ Mh s y
  g1 : ∀ s, ∑ y, Mh s y = 1
  hρ : ∀ s, 0 ≤ ρ s
  hγ₀ : 0 < γ
  hγ₁ : γ < 1
  hβ : 0 < β
  hNp : 0 < N
  hN : 16 * Real.exp 1 ^ 2 * β / (1 - γ) ≤ N
  hV0 : Vs 0 = (1 - γ • M)⁻¹ *ᵥ ρ
  hVs : ∀ l, Vs (l + 1) = (1 - γ • M)⁻¹ *ᵥ sig M (Vs l)
  H : ∀ l : ℕ, (l : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) → ∀ s,
      |((Mh - M) *ᵥ Vs l) s| ≤ Real.sqrt (β / N) * sig M (Vs l) s + ‖Vs l‖ * β / N

variable {M Mh : Matrix S S ℝ} {ρ : S → ℝ} {γ β N : ℝ} {Vs : ℕ → S → ℝ}

theorem Hyp.nk (h : Hyp M Mh ρ γ β N Vs) (l : ℕ) : ‖Vs (l + 1)‖ ≤ kap γ * ‖Vs l‖ := by
  have hform : ∃ ρ' : S → ℝ, (∀ s, 0 ≤ ρ' s) ∧ Vs l = (1 - γ • M)⁻¹ *ᵥ ρ' := by
    cases l with
    | zero => exact ⟨ρ, h.hρ, h.hV0⟩
    | succ m => exact ⟨sig M (Vs m), sig_nonneg M _, h.hVs m⟩
  obtain ⟨ρ', h1', h2'⟩ := hform
  have := l11c M h.h0 h.h1 ρ' h1' γ h.hγ₀ h.hγ₁
  rw [h.hVs l, h2']
  unfold kap
  rw [one_div_mul_eq_div]
  exact this

theorem Hyp.npow (h : Hyp M Mh ρ γ β N Vs) (l : ℕ) : ‖Vs (l + 1)‖ ≤ kap γ ^ l * ‖Vs 1‖ := by
  have hκ0 := (numA γ β N h.hγ₀ h.hγ₁ h.hβ h.hNp h.hN).2.2.2.2.2.2.1
  induction l with
  | zero => simp
  | succ m ih =>
    calc ‖Vs (m + 1 + 1)‖ ≤ kap γ * ‖Vs (m + 1)‖ := h.nk (m + 1)
      _ ≤ kap γ * (kap γ ^ m * ‖Vs 1‖) := mul_le_mul_of_nonneg_left ih hκ0.le
      _ = kap γ ^ (m + 1) * ‖Vs 1‖ := by ring

theorem Hyp.lvl (h : Hyp M Mh ρ γ β N Vs) (l : ℕ)
    (hl : (l : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ))) (s : S) :
    |((1 - γ • Mh)⁻¹ *ᵥ ((Mh - M) *ᵥ Vs l)) s| ≤
      Real.sqrt (β / N) * ((1 - γ • Mh)⁻¹ *ᵥ sig M (Vs l)) s + ‖Vs l‖ * xx γ β N := by
  have hγ0 := h.hγ₀.le
  have h1γ : (1 : ℝ) - γ ≠ 0 := by linarith [h.hγ₁]
  have hNne : N ≠ 0 := h.hNp.ne'
  have hh := Rabs Mh h.g0 h.g1 γ hγ0 h.hγ₁ ((Mh - M) *ᵥ Vs l)
    (Real.sqrt (β / N) • sig M (Vs l) + fun _ => ‖Vs l‖ * β / N) (fun s => by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact h.H l hl s) s
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Rconst Mh h.g0 h.g1 γ hγ0 h.hγ₁, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hh
  have : ‖Vs l‖ * β / N / (1 - γ) = ‖Vs l‖ * xx γ β N := by unfold xx; field_simp
  rw [this] at hh
  exact hh

theorem Hyp.IH (h : Hyp M Mh ρ γ β N Vs) (L : ℕ)
    (hL : ∀ l : ℕ, l ≤ L → (l : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ))) (hL1 : 1 ≤ L) :
    ∀ j l : ℕ, l + j = L → ∀ s,
      ((1 - γ • Mh)⁻¹ *ᵥ sig M (Vs l)) s ≤
        ‖Vs 1‖ * kap γ ^ l * (2 + Real.sqrt (xx γ β N) ^ j * gg γ) := by
  obtain ⟨hx0, hx64, hq8, -, hγθκ, hκg, hκ0, hg0⟩ := numA γ β N h.hγ₀ h.hγ₁ h.hβ h.hNp h.hN
  have hγ0 := h.hγ₀.le
  have h1γ : 0 < 1 - γ := by linarith [h.hγ₁]
  have hqn : 0 ≤ Real.sqrt (xx γ β N) := Real.sqrt_nonneg _
  have hθ0 : 0 ≤ Real.sqrt (β / N) := Real.sqrt_nonneg _
  have hn1 : 0 ≤ ‖Vs 1‖ := norm_nonneg _
  intro j
  induction j with
  | zero =>
    intro l hl s
    obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hb := Rmonom Mh h.g0 h.g1 γ hγ0 h.hγ₁ (sig M (Vs l)) (fun _ => ‖Vs l‖)
      (fun s => sig_le M h.h0 h.h1 _ s) s
    rw [Rconst Mh h.g0 h.g1 γ hγ0 h.hγ₁] at hb
    have hn : ‖Vs l‖ ≤ kap γ ^ m * ‖Vs 1‖ := by rw [hm]; exact h.npow m
    calc _ ≤ ‖Vs l‖ / (1 - γ) := hb
      _ ≤ kap γ ^ m * ‖Vs 1‖ / (1 - γ) := div_le_div_of_nonneg_right hn h1γ.le
      _ = ‖Vs 1‖ * kap γ ^ l * gg γ := by
          rw [hm, pow_succ, div_eq_mul_one_div, ← hκg]; ring
      _ ≤ ‖Vs 1‖ * kap γ ^ l * (2 + Real.sqrt (xx γ β N) ^ 0 * gg γ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [pow_zero, one_mul]; linarith
  | succ j ih =>
    intro l hl s
    have hlT' : ((l + 1 : ℕ) : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) := hL _ (by omega)
    have hid := congrFun (Rdiff M Mh h.h0 h.h1 h.g0 h.g1 γ hγ0 h.hγ₁ (sig M (Vs l))) s
    rw [← h.hVs l, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hid
    have h2 := h.lvl (l + 1) hlT' s
    have h3 := ih (l + 1) (by omega) s
    have hn := h.npow l
    have hV : Vs (l + 1) s ≤ ‖Vs (l + 1)‖ := (le_abs_self _).trans (by
      have := norm_le_pi_norm (Vs (l + 1)) s
      rwa [Real.norm_eq_abs] at this)
    have hE := (abs_le.mp h2).2
    have t1 : γ * (Real.sqrt (β / N) * (‖Vs 1‖ * kap γ ^ (l + 1) *
          (2 + Real.sqrt (xx γ β N) ^ j * gg γ))) =
        ‖Vs 1‖ * kap γ ^ l * (Real.sqrt (xx γ β N) *
          (2 + Real.sqrt (xx γ β N) ^ j * gg γ)) := by
      rw [← hγθκ, pow_succ]; ring
    have t0 : γ * (Real.sqrt (β / N) * ((1 - γ • Mh)⁻¹ *ᵥ sig M (Vs (l + 1))) s) ≤
        γ * (Real.sqrt (β / N) * (‖Vs 1‖ * kap γ ^ (l + 1) *
          (2 + Real.sqrt (xx γ β N) ^ j * gg γ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hθ0) hγ0
    have t2 : ‖Vs (l + 1)‖ * (1 + γ * xx γ β N) ≤
        kap γ ^ l * ‖Vs 1‖ * (1 + γ * xx γ β N) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have t3 : γ * xx γ β N + 2 * Real.sqrt (xx γ β N) ≤ 1 := by
      have := mul_le_of_le_one_left hx0 h.hγ₁.le
      linarith only [this, hx64, hq8]
    have t4 : ‖Vs 1‖ * kap γ ^ l * (1 + γ * xx γ β N + Real.sqrt (xx γ β N) *
          (2 + Real.sqrt (xx γ β N) ^ j * gg γ)) ≤
        ‖Vs 1‖ * kap γ ^ l * (2 + Real.sqrt (xx γ β N) ^ (j + 1) * gg γ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ]
      linarith only [t3]
    have t5 : γ * ((1 - γ • Mh)⁻¹ *ᵥ ((Mh - M) *ᵥ Vs (l + 1))) s ≤
        γ * (Real.sqrt (β / N) * ((1 - γ • Mh)⁻¹ *ᵥ sig M (Vs (l + 1))) s +
          ‖Vs (l + 1)‖ * xx γ β N) :=
      mul_le_mul_of_nonneg_left hE hγ0
    rw [hid]
    linarith only [t0, t1, t2, t4, t5, hV]

theorem core80 (h : Hyp M Mh ρ γ β N Vs) :
    ∀ s, |((1 - γ • Mh)⁻¹ *ᵥ ρ) s - ((1 - γ • M)⁻¹ *ᵥ ρ) s| ≤
      γ * β / ((1 - γ) * N) * ‖Vs 0‖ + 4 * γ * Real.sqrt (β / N) * ‖Vs 1‖ := by
  obtain ⟨hx0, hx64, hq8, hqe, hγθκ, hκg, hκ0, hg0⟩ := numA γ β N h.hγ₀ h.hγ₁ h.hβ h.hNp h.hN
  obtain ⟨hL1, hLT, hqL⟩ := numB γ h.hγ₀ h.hγ₁ _ (Real.sqrt_nonneg (xx γ β N)) hqe
  have hγ0 := h.hγ₀.le
  have h1γ : (1 : ℝ) - γ ≠ 0 := by linarith [h.hγ₁]
  have hNne : N ≠ 0 := h.hNp.ne'
  have hθ0 : 0 ≤ Real.sqrt (β / N) := Real.sqrt_nonneg _
  have hn1 : 0 ≤ ‖Vs 1‖ := norm_nonneg _
  have hIH := h.IH _ (fun l hl => le_trans (by exact_mod_cast hl) hLT) hL1
  intro s
  have hid := congrFun (Rdiff M Mh h.h0 h.h1 h.g0 h.g1 γ hγ0 h.hγ₁ ρ) s
  rw [← h.hV0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hid
  rw [hid, ← h.hV0]
  have e : Vs 0 s + γ * ((1 - γ • Mh)⁻¹ *ᵥ ((Mh - M) *ᵥ Vs 0)) s - Vs 0 s =
      γ * ((1 - γ • Mh)⁻¹ *ᵥ ((Mh - M) *ᵥ Vs 0)) s := by ring
  rw [e, abs_mul, abs_of_nonneg hγ0]
  have hT0 : ((0 : ℕ) : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) :=
    le_trans (by exact_mod_cast Nat.zero_le _) hLT
  have h2 := h.lvl 0 hT0 s
  have h3 := hIH ⌊Real.log (Real.exp 1 / (1 - γ))⌋₊ 0 (by omega) s
  rw [pow_zero, mul_one] at h3
  have hx' : γ * β / ((1 - γ) * N) = γ * xx γ β N := by unfold xx; field_simp
  rw [hx']
  have h4 : ((1 - γ • Mh)⁻¹ *ᵥ sig M (Vs 0)) s ≤ ‖Vs 1‖ * 3 :=
    le_trans h3 (mul_le_mul_of_nonneg_left (by linarith only [hqL]) hn1)
  have h5 := mul_le_mul_of_nonneg_left h2 hγ0
  have h6 : γ * (Real.sqrt (β / N) * ((1 - γ • Mh)⁻¹ *ᵥ sig M (Vs 0)) s) ≤
      γ * (Real.sqrt (β / N) * (‖Vs 1‖ * 3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hθ0) hγ0
  have h7 := mul_nonneg (mul_nonneg hγ0 hθ0) hn1
  linarith only [h5, h6, h7]

end BreakingSampleAux

namespace BreakingSampleAux

open FoundationsML.ReinforcementLearning BreakingSample.Perturbed Matrix

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem valres (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) :
    (1 - γ • policyMatrix P π)⁻¹ *ᵥ policyReward r π = value P r γ π :=
  res_unique _ (fun s y => (hP s (π s)).1 y) (fun s => (hP s (π s)).2) γ hγ₀ hγ₁ _ _ (fun s => by
    have := bell P hP r γ hγ₀ hγ₁ π s
    show value P r γ π s - γ * ∑ x, P s (π s) x * value P r γ π x = r s (π s)
    linarith)

theorem final80 (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (hM : IsDiscountedMDP P r γ)
    (Phat : S → A → S → ℝ) (hPhat : IsTransitionKernel Phat) (π : S → A) (β : ℝ) (hβ : 0 < β)
    (N : ℕ)
    (H : ∀ l : ℕ, (l : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) → ∀ s,
      |((policyMatrix Phat π - policyMatrix P π) *ᵥ auxV P r γ π l) s| ≤
        Real.sqrt (β / N) * Real.sqrt (varPi P π (auxV P r γ π l) s) +
          ‖auxV P r γ π l‖ * β / N)
    (hN : 16 * Real.exp 1 ^ 2 * β / (1 - γ) ≤ N) :
    (∀ s, |value Phat r γ π s - value P r γ π s| ≤
        γ * β / ((1 - γ) * N) * ‖value P r γ π‖ +
          4 * γ * Real.sqrt (β / N) * ‖resolvent P γ π *ᵥ
            (fun s => Real.sqrt (varPi P π (value P r γ π) s))‖) ∧
      ∀ s, |value Phat r γ π s - value P r γ π s| ≤
        6 / (1 - γ) * Real.sqrt (β / (N * (1 - γ))) := by
  obtain ⟨hP, hr, hγ₀, hγ₁, -, -⟩ := hM
  have h1γ : 0 < 1 - γ := by linarith
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hyp : Hyp (policyMatrix P π) (policyMatrix Phat π) (policyReward r π) γ β (N : ℝ)
      (auxV P r γ π) :=
    { h0 := fun s y => (hP s (π s)).1 y
      h1 := fun s => (hP s (π s)).2
      g0 := fun s y => (hPhat s (π s)).1 y
      g1 := fun s => (hPhat s (π s)).2
      hρ := fun s => (hr s (π s)).1
      hγ₀ := hγ₀
      hγ₁ := hγ₁
      hβ := hβ
      hNp := hNp
      hN := hN
      hV0 := rfl
      hVs := fun _ => rfl
      H := H }
  have a0 : auxV P r γ π 0 = value P r γ π := valres P hP r γ hγ₀.le hγ₁ π
  have a1 : auxV P r γ π 1 = resolvent P γ π *ᵥ
      (fun s => Real.sqrt (varPi P π (value P r γ π) s)) := by rw [← a0]; rfl
  have hc : ∀ s, |value Phat r γ π s - value P r γ π s| ≤
      γ * β / ((1 - γ) * N) * ‖value P r γ π‖ +
        4 * γ * Real.sqrt (β / N) * ‖resolvent P γ π *ᵥ
          (fun s => Real.sqrt (varPi P π (value P r γ π) s))‖ := by
    intro s
    have h := core80 hyp s
    rw [valres Phat hPhat r γ hγ₀.le hγ₁ π, valres P hP r γ hγ₀.le hγ₁ π, a0, a1] at h
    exact h
  refine ⟨hc, fun s => le_trans (hc s) ?_⟩
  obtain ⟨hx0, hx64, hq8, -, hγθκ, hκg, hκ0, hg0⟩ := numA γ β N hγ₀ hγ₁ hβ hNp hN
  have hb := res_bound _ hyp.h0 hyp.h1 γ hγ₀.le hγ₁ (policyReward r π) 1 hyp.hρ
    (fun s => (hr s (π s)).2)
  rw [valres P hP r γ hγ₀.le hγ₁ π] at hb
  have hn0 : ‖value P r γ π‖ ≤ 1 / (1 - γ) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (hb s).1]
    exact (hb s).2
  have hn1 : ‖resolvent P γ π *ᵥ (fun s => Real.sqrt (varPi P π (value P r γ π) s))‖ ≤
      kap γ * (1 / (1 - γ)) := by
    have := hyp.nk 0
    rw [zero_add, a0, a1] at this
    exact le_trans this (mul_le_mul_of_nonneg_left hn0 hκ0.le)
  have hx' : γ * β / ((1 - γ) * N) = γ * xx γ β N := by
    unfold xx
    have : (1 : ℝ) - γ ≠ 0 := h1γ.ne'
    have : (N : ℝ) ≠ 0 := hNp.ne'
    field_simp
  have hθ0 : 0 ≤ Real.sqrt (β / N) := Real.sqrt_nonneg _
  have hqn : 0 ≤ Real.sqrt (xx γ β N) := Real.sqrt_nonneg _
  have hqsq : Real.sqrt (xx γ β N) ^ 2 = xx γ β N := Real.sq_sqrt hx0
  have hinv : 0 ≤ 1 / (1 - γ) := by positivity
  have t1 : γ * xx γ β N * ‖value P r γ π‖ ≤ γ * xx γ β N * (1 / (1 - γ)) :=
    mul_le_mul_of_nonneg_left hn0 (mul_nonneg hγ₀.le hx0)
  have t2 : 4 * γ * Real.sqrt (β / N) * ‖resolvent P γ π *ᵥ
      (fun s => Real.sqrt (varPi P π (value P r γ π) s))‖ ≤
      4 * γ * Real.sqrt (β / N) * (kap γ * (1 / (1 - γ))) :=
    mul_le_mul_of_nonneg_left hn1 (by positivity)
  have t3 : 4 * γ * Real.sqrt (β / N) * (kap γ * (1 / (1 - γ))) =
      4 * Real.sqrt (xx γ β N) * (1 / (1 - γ)) := by rw [← hγθκ]; ring
  have t4 : γ * xx γ β N ≤ 2 * Real.sqrt (xx γ β N) := by
    have e1 : γ * xx γ β N ≤ xx γ β N := mul_le_of_le_one_left hx0 hγ₁.le
    have e2 : Real.sqrt (xx γ β N) ^ 2 ≤ Real.sqrt (xx γ β N) * 1 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith only [hq8]) hqn
    linarith only [e1, e2, hqsq, hqn]
  have t5 : γ * xx γ β N * (1 / (1 - γ)) ≤ 2 * Real.sqrt (xx γ β N) * (1 / (1 - γ)) :=
    mul_le_mul_of_nonneg_right t4 hinv
  have t6 : 6 / (1 - γ) * Real.sqrt (β / (N * (1 - γ))) =
      6 * Real.sqrt (xx γ β N) * (1 / (1 - γ)) := by unfold xx; ring
  rw [hx', t6]
  linarith only [t1, t2, t3, t5]

end BreakingSampleAux

open FoundationsML.ReinforcementLearning Matrix in
theorem solution {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (hM : BreakingSample.Perturbed.IsDiscountedMDP P r γ)
    (Phat : S → A → S → ℝ) (hPhat : IsTransitionKernel Phat)
    (π : S → A) (β₁ : ℝ) (hβ₁ : 0 < β₁) (N : ℕ)
    (h75 : ∀ l : ℕ, (l : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) → ∀ s,
      |((BreakingSample.Perturbed.policyMatrix Phat π - BreakingSample.Perturbed.policyMatrix P π) *ᵥ BreakingSample.Perturbed.auxV P r γ π l) s|
        ≤ Real.sqrt (β₁ / N) * Real.sqrt (BreakingSample.Perturbed.varPi P π (BreakingSample.Perturbed.auxV P r γ π l) s)
          + ‖BreakingSample.Perturbed.auxV P r γ π l‖ * β₁ / N)
    (hN : 16 * Real.exp 1 ^ 2 * β₁ / (1 - γ) ≤ N) :
    ‖fun s => BreakingSample.Perturbed.value Phat r γ π s - BreakingSample.Perturbed.value P r γ π s‖
      ≤ γ * β₁ / ((1 - γ) * N) * ‖BreakingSample.Perturbed.value P r γ π‖
        + 4 * γ * Real.sqrt (β₁ / N)
          * ‖BreakingSample.Perturbed.resolvent P γ π *ᵥ (fun s => Real.sqrt (BreakingSample.Perturbed.varPi P π (BreakingSample.Perturbed.value P r γ π) s))‖ := by
  have h := (BreakingSampleAux.final80 P r γ hM Phat hPhat π β₁ hβ₁ N h75 hN).1
  have h1γ : 0 < 1 - γ := by linarith [hM.2.2.2.1]
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hγ0 : 0 ≤ γ := hM.2.2.1.le
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (div_nonneg (mul_nonneg hγ0 hβ₁.le)
    (mul_nonneg h1γ.le hNp.le)) (norm_nonneg _)) (mul_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) hγ0) (Real.sqrt_nonneg _)) (norm_nonneg _)))]
  intro s
  rw [Real.norm_eq_abs]
  exact h s
