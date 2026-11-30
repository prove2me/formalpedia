-- Prove2me | solution 1 for MonoIncExtrap.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T10:04:57.333467+00:00
-- url     : https://prove2.me/submissions/d2146007-5e2e-4ee8-8da2-d4c76b21ebd5

import Definitions.hex_df.hex_3a.Def_MonoIncExtrap_Algorithm1
import Theorems.hex_a2.hex_e0.Thm_MonoIncExtrap_lemma_3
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

private theorem prefix_le {n : ℕ} {I : Input (E n)} {x γ N k j}
    (h : IsPrefix I x γ N k) (hj : j ≤ k) : IsPrefix I x γ N j :=
  ⟨h.x_zero, h.x_one, h.γ_zero, fun i hi => h.least i (by omega),
    fun i hi => h.γ_succ i (by omega), fun i hi => h.x_succ i (by omega),
    fun i hi => h.no_stop i (by omega)⟩

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg1.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg1.Standing B I xstar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {γ : ℕ → ℝ} {n' : ℕ → ℕ} {k : ℕ}
    (hx : Alg1.IsPrefix I x γ n' k) (hk : 1 ≤ k) :
    1 / 2 * Alg1.theta I γ 1 * ‖x 0 - xstar‖ ^ 2
        - 1 / 2 * (1 + 2 * I.μ * Alg1.gammaTilde I γ k) * Alg1.theta I γ k *
          ‖x (k + 1) - xstar‖ ^ 2 ≥
      -(Alg1.gammaTilde I γ k * Alg1.theta I γ k *
          ⟪Alg1.DeltaTilde I x γ (k + 1), x (k + 1) - xstar⟫_ℝ)
        + Alg1.Rk I x γ k := by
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
  have walk (s : ℕ) (hs : s ≤ k) :
      1/2 * theta I γ 1 * ‖x 0 - xstar‖^2 - 1/2 * theta I γ (s+1) * ‖x (s+1) - xstar‖^2 ≥
        -(gammaTilde I γ s * theta I γ s * ⟪DeltaTilde I x γ (s+1), x (s+1)-xstar⟫_ℝ)
        + Rk I x γ s := by
    induction s with
    | zero => simp [first, Rk, hx.x_one, hx.x_zero]
    | succ s ih =>
      specialize ih (by omega)
      let t := s+1
      have ht : 1 ≤ t := by dsimp [t]; omega
      have htk : t ≤ k := hs
      obtain ⟨hv, hform⟩ := MonoIncExtrap.lemma_3 hI (prefix_le hx htk) ht
      obtain ⟨b, hb, _⟩ := hv
      obtain ⟨c, hc, _⟩ := hI.solution
      have hstrong := hI.assumption.strong _ ⟨b,hb⟩ _ ⟨c,hc⟩ _ (MonoIncExtrap.lemma_3 hI (prefix_le hx htk) ht).1 0 hI.solution
      rw [sub_zero, hform, real_inner_smul_left] at hstrong
      have hg := gp t htk
      have hθ := thp t (by omega)
      have hm := (le_inv_mul_iff₀ hg).mp hstrong
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hm
      have polar := norm_add_sq_real (x t - x (t+1)) (x (t+1) - xstar)
      rw [sub_add_sub_cancel, norm_sub_rev (x t) (x (t+1))] at polar
      rw [inner_sub_left] at polar
      have cross : ⟪DeltaTilde I x γ t, x (t+1)-xstar⟫_ℝ =
          ⟪DeltaTilde I x γ t, x (t+1)-x t⟫_ℝ + ⟪DeltaTilde I x γ t, x t-xstar⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel]
      have cancel : gammaTilde I γ t * betaSeq I γ t * theta I γ t *
          ⟪DeltaTilde I x γ t, x t-xstar⟫_ℝ =
          gammaTilde I γ s * theta I γ s * ⟪DeltaTilde I x γ t, x t-xstar⟫_ℝ := by
        by_cases h : s = 0
        · subst s; simp [t, first]
        · rw [weight_shift hI (by omega : 1 ≤ s) (step_bounds hI hx s (by omega)).1
              (step_bounds hI hx t htk).1]
      change _ - 1/2 * theta I γ (t+1) * _ ≥ _ + Rk I x γ (s+1)
      rw [theta_next I γ ht]
      simp only [Rk, Finset.sum_Icc_succ_top (by omega : 1 ≤ s+1)]
      change _ - _ ≥ _ + (Rk I x γ s + _)
      rw [cross] at hm
      change _ - 1/2 * theta I γ t * ‖x t - xstar‖^2 ≥
        -(gammaTilde I γ s * theta I γ s * ⟪DeltaTilde I x γ t, x t-xstar⟫_ℝ) + _ at ih
      change _ - _ ≥ -(gammaTilde I γ t * theta I γ t * _) +
        (Rk I x γ s + (gammaTilde I γ t * betaSeq I γ t * theta I γ t * _ +
          1/2 * theta I γ t * ‖x (t+1)-x t‖^2))
      linarith only [ih, cancel, mul_le_mul_of_nonneg_left hm hθ.le,
        congrArg (fun a : ℝ => theta I γ t * a) polar]
  have res := walk k le_rfl
  rw [theta_next I γ hk] at res
  linarith only [res]
