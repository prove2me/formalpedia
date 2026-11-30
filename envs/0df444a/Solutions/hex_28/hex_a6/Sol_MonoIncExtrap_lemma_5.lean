-- Prove2me | solution 1 for MonoIncExtrap.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T10:05:01.513514+00:00
-- url     : https://prove2.me/submissions/e0defcc6-2172-4962-af95-4ded31970010

import Definitions.hex_df.hex_3a.Def_MonoIncExtrap_Algorithm1
import Theorems.hex_15.hex_72.Thm_MonoIncExtrap_lemma_4
open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap MonoIncExtrap.Alg1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem step_bounds {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N k} (hx : IsPrefix I x γ N k) :
    ∀ i ≤ k, 0 < γ i ∧ γ i ≤ I.γ0 := by
  intro i
  induction i with
  | zero => simp [hx.γ_zero, h.γ0_pos]
  | succ i ih =>
    intro hi
    have hp := (ih (by omega)).1
    rw [hx.γ_succ i (by omega), Input.step]
    have hm := lt_min h.γ0_pos (mul_pos (inv_pos.mpr h.δ_pos) hp)
    exact ⟨mul_pos hm (pow_pos h.δ_pos _),
      (mul_le_of_le_one_right hm.le (pow_le_one₀ h.δ_pos.le h.δ_lt_one.le)).trans (min_le_left ..)⟩

private theorem eta_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) : I.η < 1 / 3 := by
  have hν := h.ν_le
  have hp : 0 < 1 + I.ν := by linarith [h.ν_pos]
  have hη := (lt_div_iff₀ hp).mp h.η_lt
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]

private theorem theta_next {n : ℕ} (I : Input (E n)) (γ : ℕ → ℝ) {t : ℕ}
    (ht : 1 ≤ t) : theta I γ (t+1) = theta I γ t * (1 + 2 * I.μ * gammaTilde I γ t) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [theta, Nat.succ_sub_one]
  rw [Finset.prod_Icc_succ_top (by omega)]
  simp [gammaTilde, div_eq_mul_inv, mul_assoc]

private theorem weight_shift {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {γ : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hp : 0 < γ t) (hg : 0 < γ (t+1)) :
    gammaTilde I γ (t+1) * betaSeq I γ (t+1) * theta I γ (t+1) =
      gammaTilde I γ t * theta I γ t := by
  have he : 0 < 1 - I.η := by linarith [eta_bound h]
  have hf : 0 < 1 + 2 * I.μ * γ t / (1-I.η) := by have := h.μ_pos; positivity
  rw [theta_next I γ ht]
  simp only [gammaTilde, betaSeq, Nat.add_one_sub_one, Input.beta]
  rw [← mul_div_assoc (2 * I.μ) (γ t) (1-I.η)]
  generalize 1 + 2 * I.μ * γ t / (1-I.η) = f at hf ⊢
  field_simp

private theorem line_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N k} (hx : IsPrefix I x γ N k) {t : ℕ}
    (ht : 1 ≤ t) (hk : t ≤ k) :
    gammaTilde I γ t * ‖DeltaTilde I x γ (t+1)‖ ≤ I.ν * ‖x (t+1) - x t‖ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hg := (step_bounds h hx (j+1) hk).1
  have he : 0 < 1 - I.η := by linarith [eta_bound h]
  have htest := (hx.least j (by omega)).1
  change I.LineSearch _ _ _ at htest
  rw [← hx.γ_succ j (by omega), ← hx.x_succ j (by omega)] at htest
  unfold Input.LineSearch at htest
  simpa only [DeltaTilde, Delta, Nat.add_one_sub_one] using
    (show gammaTilde I γ (j+1) * ‖I.F (x (j+2)) - I.F (x (j+1)) -
      (I.η * (γ (j+1))⁻¹) • (x (j+2) - x (j+1))‖ ≤ _ from calc
        _ ≤ gammaTilde I γ (j+1) * (I.ν * (1-I.η) * (γ (j+1))⁻¹ * _) :=
          mul_le_mul_of_nonneg_left htest (div_pos hg he).le
        _ = _ := by unfold gammaTilde; field_simp)

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg1.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg1.Standing B I xstar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {γ : ℕ → ℝ} {n' : ℕ → ℕ} {k : ℕ}
    (hx : Alg1.IsPrefix I x γ n' k) (hk : 1 ≤ k) :
    ‖x (k + 1) - xstar‖ ^ 2 ≤
      1 / ((1 - 2 * I.ν ^ 2) * Alg1.theta I γ k) * ‖x 0 - xstar‖ ^ 2 := by
  have he : 0 < 1 - I.η := by linarith [eta_bound hI]
  have gp (i) (hi : i ≤ k) : 0 < gammaTilde I γ i :=
    div_pos (step_bounds hI hx i hi).1 he
  have thp (i) (hi : i ≤ k+1) : 0 < theta I γ i := by
    apply Finset.prod_pos
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have := (step_bounds hI hx j (by omega)).1
    have := hI.μ_pos
    positivity
  have first : DeltaTilde I x γ 1 = 0 := by simp [DeltaTilde, Delta, hx.x_one, hx.x_zero]
  have bound (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) (v : E n) :
      |gammaTilde I γ t * theta I γ t * ⟪DeltaTilde I x γ (t+1), v⟫_ℝ| ≤
        theta I γ t * (I.ν * ‖x (t+1)-x t‖ * ‖v‖) := by
    have hg := gp t htk
    have hθ := thp t (by omega)
    rw [abs_mul, abs_of_pos (mul_pos hg hθ)]
    calc
      _ ≤ (gammaTilde I γ t * theta I γ t) * (‖DeltaTilde I x γ (t+1)‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by positivity)
      _ = theta I γ t * ((gammaTilde I γ t * ‖DeltaTilde I x γ (t+1)‖) * ‖v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (line_bound hI hx ht htk) (norm_nonneg v)) hθ.le
  have remn (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) :
      1/4 * theta I γ t * ‖x (t+1) - x t‖^2 ≤ Rk I x γ t := by
    induction t with
    | zero => omega
    | succ s ih =>
      rw [Rk, Finset.sum_Icc_succ_top (by omega)]
      change _ ≤ Rk I x γ s + _
      by_cases hz : s = 0
      · subst s
        simp [Rk, first, theta]
        nlinarith [sq_nonneg ‖x 2 - x 1‖]
      have hs : 1 ≤ s := by omega
      specialize ih hs (by omega)
      rw [weight_shift hI hs (step_bounds hI hx s (by omega)).1 (step_bounds hI hx (s+1) htk).1]
      have hθ := (thp s (by omega)).le
      have hnext : theta I γ s ≤ theta I γ (s+1) := by
        rw [theta_next I γ hs]
        have := gp s (by omega)
        nlinarith [mul_nonneg hθ (mul_nonneg hI.μ_pos.le this.le)]
      have hc := neg_le_of_abs_le (bound s hs (by omega) (x (s+2)-x (s+1)))
      have hν := mul_le_mul_of_nonneg_right hI.ν_le
        (mul_nonneg (norm_nonneg (x (s+1)-x s)) (norm_nonneg (x (s+2)-x (s+1))))
      nlinarith only [ih, hc, mul_le_mul_of_nonneg_left hν hθ,
        mul_nonneg hθ (sq_nonneg (‖x (s+1)-x s‖ - ‖x (s+2)-x (s+1)‖)),
        mul_le_mul_of_nonneg_right hnext (sq_nonneg ‖x (s+2)-x (s+1)‖)]
  have energy := MonoIncExtrap.lemma_4 hI hx hk
  have remk := remn k hk le_rfl
  have cross := le_of_abs_le (bound k hk le_rfl (x (k+1)-xstar))
  have hon : theta I γ 1 = 1 := by simp [theta]
  rw [hon] at energy
  have hθ := thp k (by omega)
  have hν : 0 < 1 - 2 * I.ν^2 := by
    nlinarith [hI.ν_pos, hI.ν_le, mul_nonneg (sub_nonneg.mpr hI.ν_le) (show 0 ≤ 1/2 + I.ν by linarith [hI.ν_pos])]
  rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hν hθ)]
  nlinarith only [energy, remk, cross,
    mul_nonneg hθ.le (sq_nonneg (‖x (k+1)-x k‖/2 - I.ν * ‖x (k+1)-xstar‖)),
    mul_nonneg (mul_nonneg (mul_nonneg hI.μ_pos.le (gp k le_rfl).le) hθ.le) (sq_nonneg ‖x (k+1)-xstar‖)]
