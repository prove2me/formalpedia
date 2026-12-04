-- Prove2me | solution 1 for BreakingSample.Perturbed.eq_88
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:01:42.58917+00:00
-- url     : https://prove2.me/submissions/77422cbb-f9bd-49b0-bd05-02a17bb78936

import Mathlib
import Definitions.hex_f8.hex_69.Def_BreakingSample_Perturbed_Model
import Definitions.hex_0f.hex_9b.Def_BreakingSample_Perturbed_Absorbing
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel

open BreakingSample.Perturbed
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

theorem absK (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (s : S) (a : A) :
    IsTransitionKernel (absorbKernel P s a) := by
  intro s₁ a₁
  unfold absorbKernel
  by_cases h : s₁ = s ∧ a₁ = a
  · simp only [if_pos h]
    exact ⟨fun s₂ => by split_ifs <;> norm_num, by simp⟩
  · simp only [if_neg h]
    exact hP s₁ a₁

theorem q_diff [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → A → ℝ) (s : S) (a : A) (u u' : ℝ) (s' : S) (a' : A) :
    |optQ (absorbKernel P s a) (absorbReward r s a u) γ s' a' -
      optQ (absorbKernel P s a) (absorbReward r s a u') γ s' a'| ≤ 1 / (1 - γ) * |u - u'| := by
  have hD : ∀ s₁ a₁, |absorbReward r s a u s₁ a₁ - absorbReward r s a u' s₁ a₁| ≤ |u - u'| := by
    intro s₁ a₁
    unfold absorbReward
    split_ifs
    · exact le_rfl
    · simp
  have hK := absK P hP s a
  have hopt := fun x => opt_diff (absorbKernel P s a) hK γ hγ₀ hγ₁ (absorbReward r s a u)
    (absorbReward r s a u') |u - u'| hD x
  have h1 : 0 < 1 - γ := by linarith
  unfold optQ
  have e : (absorbReward r s a u s' a' + γ * ∑ x, absorbKernel P s a s' a' x *
        optValue (absorbKernel P s a) (absorbReward r s a u) γ x) -
      (absorbReward r s a u' s' a' + γ * ∑ x, absorbKernel P s a s' a' x *
        optValue (absorbKernel P s a) (absorbReward r s a u') γ x) =
      (absorbReward r s a u s' a' - absorbReward r s a u' s' a') +
        γ * ∑ x, absorbKernel P s a s' a' x *
          (optValue (absorbKernel P s a) (absorbReward r s a u) γ x -
            optValue (absorbKernel P s a) (absorbReward r s a u') γ x) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  have hb : |∑ x, absorbKernel P s a s' a' x *
      (optValue (absorbKernel P s a) (absorbReward r s a u) γ x -
        optValue (absorbKernel P s a) (absorbReward r s a u') γ x)| ≤ |u - u'| / (1 - γ) := by
    calc _ ≤ ∑ x, |absorbKernel P s a s' a' x *
          (optValue (absorbKernel P s a) (absorbReward r s a u) γ x -
            optValue (absorbKernel P s a) (absorbReward r s a u') γ x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, absorbKernel P s a s' a' x * (|u - u'| / (1 - γ)) :=
          Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_of_nonneg ((hK s' a').1 x)]
            exact mul_le_mul_of_nonneg_left (hopt x) ((hK s' a').1 x)
      _ = |u - u'| / (1 - γ) := by rw [← Finset.sum_mul, (hK s' a').2, one_mul]
  calc _ ≤ |absorbReward r s a u s' a' - absorbReward r s a u' s' a'| +
        |γ * ∑ x, absorbKernel P s a s' a' x *
          (optValue (absorbKernel P s a) (absorbReward r s a u) γ x -
            optValue (absorbKernel P s a) (absorbReward r s a u') γ x)| := abs_add_le _ _
    _ ≤ |u - u'| + γ * (|u - u'| / (1 - γ)) := by
        rw [abs_mul, abs_of_nonneg hγ₀]
        exact add_le_add (hD s' a') (mul_le_mul_of_nonneg_left hb hγ₀)
    _ = 1 / (1 - γ) * |u - u'| := by field_simp; ring

end BreakingSampleAux

open FoundationsML.ReinforcementLearning in
theorem solution {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (hP : IsTransitionKernel P) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) (a : A) (u u' : ℝ) (hu : |u| ≤ 1 / (1 - γ)) (hu' : |u'| ≤ 1 / (1 - γ)) :
    ‖(fun s' a' => optQ (absorbKernel P s a) (absorbReward r s a u) γ s' a' -
        optQ (absorbKernel P s a) (absorbReward r s a u') γ s' a')‖ ≤
      (1 / (1 - γ)) * |u - u'| := by
  have h0 : 0 ≤ 1 / (1 - γ) * |u - u'| :=
    mul_nonneg (div_nonneg zero_le_one (by linarith)) (abs_nonneg _)
  rw [pi_norm_le_iff_of_nonneg h0]
  intro s'
  rw [pi_norm_le_iff_of_nonneg h0]
  intro a'
  rw [Real.norm_eq_abs]
  exact BreakingSampleAux.q_diff P hP γ hγ₀ hγ₁ r s a u u' s' a'
