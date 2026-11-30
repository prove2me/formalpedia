-- Prove2me | solution 1 for NumStochOpt.Stepsize.ch18_theorem_2_adaptive_sqg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:26:26.959926+00:00
-- url     : https://prove2.me/submissions/08c06957-5719-4274-bccd-6e7c867172e8

import Mathlib
import Definitions.hex_6a.hex_7c.Def_NumStochOpt_Stepsize_SQGBasics
import Theorems.hex_95.hex_10.Thm_NumStochOpt_Stepsize_eq_18_18_step_bound
import Theorems.hex_74.hex_9e.Thm_NumStochOpt_Stepsize_thm2_step1_stepsizes_not_summable
import Theorems.hex_e8.hex_a3.Thm_NumStochOpt_Stepsize_thm2_step2_stepsize_ratio_to_one

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace SQGAux


lemma cesaro_upper {w u : ℕ → ℝ} {c : ℝ} (hw : ∀ s, 0 ≤ w s)
    (hW : Tendsto (fun N => ∑ s ∈ Finset.range N, w s) atTop atTop)
    (hu : ∀ ε > 0, ∀ᶠ s in atTop, u s ≤ c + ε) :
    ∀ ε > 0, ∀ᶠ N in atTop,
      ∑ s ∈ Finset.range N, w s * u s ≤ (c + ε) * ∑ s ∈ Finset.range N, w s := by
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hu (ε / 2) (by linarith))
  set K := ∑ s ∈ Finset.range s₀, w s * u s - (c + ε / 2) * ∑ s ∈ Finset.range s₀, w s with hK
  have h1 : ∀ N ≥ s₀, ∑ s ∈ Finset.range N, w s * u s
      ≤ K + (c + ε / 2) * ∑ s ∈ Finset.range N, w s := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [K]
    | succ N hN ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have := mul_le_mul_of_nonneg_left (hs₀ N hN) (hw N)
      nlinarith
  have h2 : ∀ᶠ N in atTop, 2 * |K| / ε ≤ ∑ s ∈ Finset.range N, w s :=
    hW.eventually_ge_atTop _
  filter_upwards [h2, eventually_ge_atTop s₀] with N hN hN'
  have h3 := h1 N hN'
  rw [div_le_iff₀ hε] at hN
  nlinarith [le_abs_self K]

lemma kronecker {A c : ℕ → ℝ} (hA : ∀ s, 0 < A s) (hmono : Monotone A)
    (hAt : Tendsto A atTop atTop) {L : ℝ}
    (hS : Tendsto (fun N => ∑ s ∈ Finset.range N, c s / A s) atTop (𝓝 L)) :
    ∀ ε > 0, ∀ᶠ N in atTop, |∑ s ∈ Finset.range (N + 1), c s| ≤ ε * A N := by
  set S := fun N => ∑ s ∈ Finset.range N, c s / A s with hSdef
  have hid : ∀ N, ∑ s ∈ Finset.range (N + 1), c s
      = A N * (S (N + 1) - L) - ∑ s ∈ Finset.range N, (A (s + 1) - A s) * (S (s + 1) - L)
        + L * A 0 := by
    intro N
    induction N with
    | zero => simp [S]; field_simp [(hA 0).ne']; ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have : S (N + 2) = S (N + 1) + c (N + 1) / A (N + 1) := by
        simp [S, Finset.sum_range_succ]
      rw [this]
      field_simp [(hA (N + 1)).ne']
      ring
  intro ε hε
  have hu : ∀ η > 0, ∀ᶠ s in atTop, |S (s + 1) - L| ≤ 0 + η := by
    intro η hη
    have := (hS.comp (tendsto_add_atTop_nat 1))
    have := (Metric.tendsto_atTop.1 this) η hη
    obtain ⟨N, hN⟩ := this
    filter_upwards [eventually_ge_atTop N] with s hs
    have := hN s hs
    rw [Real.dist_eq] at this
    simp only [Function.comp] at this
    linarith
  have hv : ∀ s, 0 ≤ A (s + 1) - A s := fun s => sub_nonneg.2 (hmono (Nat.le_succ s))
  have hsumv : ∀ N, ∑ s ∈ Finset.range N, (A (s + 1) - A s) = A N - A 0 :=
    fun N => Finset.sum_range_sub A N
  have hW : Tendsto (fun N => ∑ s ∈ Finset.range N, (A (s + 1) - A s)) atTop atTop := by
    simp_rw [hsumv]; exact tendsto_atTop_add_const_right _ _ hAt
  have hc := cesaro_upper hv hW hu (ε / 3) (by linarith)
  have hc' : ∀ η > 0, ∀ᶠ s in atTop, |S (s + 1) - L| ≤ η := by
    intro η hη; filter_upwards [hu η hη] with s hs; linarith
  filter_upwards [hc, hc' (ε / 3) (by linarith), hAt.eventually_ge_atTop (3 * |L * A 0| / ε)]
    with N h1 h2 h3
  rw [hid N, hsumv] at *
  rw [div_le_iff₀ hε] at h3
  have hAN := hA N
  have hA0 := hA 0
  have e1 : |A N * (S (N + 1) - L)| ≤ ε / 3 * A N := by
    rw [abs_mul, abs_of_pos hAN]; nlinarith
  have e2 : |∑ s ∈ Finset.range N, (A (s + 1) - A s) * (S (s + 1) - L)| ≤ ε / 3 * A N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ s ∈ Finset.range N, |(A (s + 1) - A s) * (S (s + 1) - L)|
        = ∑ s ∈ Finset.range N, (A (s + 1) - A s) * |S (s + 1) - L| := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [abs_mul, abs_of_nonneg (hv s)]
    rw [this]
    nlinarith
  calc _ ≤ |A N * (S (N + 1) - L)| + |∑ s ∈ Finset.range N, (A (s + 1) - A s) * (S (s + 1) - L)|
        + |L * A 0| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_sub _ _
    _ ≤ ε * A N := by linarith

end SQGAux


open Filter Topology
open scoped InnerProductSpace

namespace SQGAux
open NumStochOpt.Stepsize

variable {n : ℕ}

lemma proj_spec (X : Set (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (y : EuclideanSpace ℝ (Fin n)) :
    NumStochOpt.QuasiFejer.projX X y ∈ X ∧
      ∀ z ∈ X, ‖y - NumStochOpt.QuasiFejer.projX X y‖ ≤ ‖y - z‖ := by
  obtain ⟨v, hv, hvmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hX_ne hX_closed.isComplete hX_conv y
  have hb : BddBelow (Set.range fun w : X => ‖y - (w : EuclideanSpace ℝ (Fin n))‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hex : ∃ x ∈ X, ∀ z ∈ X, ‖y - x‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    refine ⟨v, hv, fun z hz => ?_⟩
    have : ‖y - v‖ ≤ ‖y - z‖ := by rw [hvmin]; exact ciInf_le hb ⟨z, hz⟩
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  unfold NumStochOpt.QuasiFejer.projX
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  refine ⟨h1, fun z hz => ?_⟩
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h2 z hz)

lemma proj_dist_le (X : Set (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (y z : EuclideanSpace ℝ (Fin n))
    (hz : z ∈ X) :
    ‖NumStochOpt.QuasiFejer.projX X y - z‖ ≤ ‖y - z‖ := by
  obtain ⟨hp, hmin⟩ := proj_spec X hX_ne hX_closed hX_conv y
  set p := NumStochOpt.QuasiFejer.projX X y
  have hb : BddBelow (Set.range fun w : X => ‖y - (w : EuclideanSpace ℝ (Fin n))‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have heq : ‖y - p‖ = ⨅ w : X, ‖y - (w : EuclideanSpace ℝ (Fin n))‖ := by
    have : Nonempty X := ⟨⟨p, hp⟩⟩
    apply le_antisymm
    · exact le_ciInf (fun w => hmin w w.2)
    · exact ciInf_le hb ⟨p, hp⟩
  have hin := (norm_eq_iInf_iff_real_inner_le_zero hX_conv hp).1 heq z hz
  -- ‖y - z‖² = ‖y - p‖² + ‖p - z‖² - 2⟪y - p, z - p⟫ ≥ ‖p - z‖²
  have e : y - z = (y - p) - (z - p) := by abel
  have h2 : ‖p - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    rw [e, norm_sub_sq_real (y - p) (z - p), ← norm_neg (z - p), neg_sub]
    nlinarith [sq_nonneg ‖y - p‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

lemma iter_mem (X : Set (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (x ξ : ℕ → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → ℝ) (hx0 : x 0 ∈ X)
    (hrec : ∀ s, x (s + 1) = NumStochOpt.QuasiFejer.projX X (x s - ρ s • ξ s)) :
    ∀ s, x s ∈ X := by
  intro s
  induction s with
  | zero => exact hx0
  | succ k _ => rw [hrec k]; exact (proj_spec X hX_ne hX_closed hX_conv _).1

/-- The basic one-step inequality of the projection method. -/
lemma basic_ineq (X : Set (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (x ξ : ℕ → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → ℝ) (xstar : EuclideanSpace ℝ (Fin n))
    (hxstar : xstar ∈ X)
    (hrec : ∀ s, x (s + 1) = NumStochOpt.QuasiFejer.projX X (x s - ρ s • ξ s)) (s : ℕ) :
    2 * ρ s * ⟪x s - xstar, ξ s⟫_ℝ ≤
      ‖x s - xstar‖ ^ 2 - ‖x (s + 1) - xstar‖ ^ 2 + ρ s ^ 2 * ‖ξ s‖ ^ 2 := by
  have h1 := proj_dist_le X hX_ne hX_closed hX_conv (x s - ρ s • ξ s) xstar hxstar
  rw [← hrec s] at h1
  have h2 : ‖x (s + 1) - xstar‖ ^ 2 ≤ ‖x s - ρ s • ξ s - xstar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have e : x s - ρ s • ξ s - xstar = (x s - xstar) - ρ s • ξ s := by abel
  rw [e, norm_sub_sq_real (x s - xstar) (ρ s • ξ s), inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  linarith

lemma rho_pos (x ξ : ℕ → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → ℝ) (a δ : ℝ)
    (ha : 1 < a) (hρ0 : 0 < ρ 0)
    (hrule : ∀ s, ρ (s + 1) = ρ s * a ^ (⟪ξ (s + 1), x s - x (s + 1)⟫_ℝ - δ * ρ s)) :
    ∀ s, 0 < ρ s := by
  intro s
  induction s with
  | zero => exact hρ0
  | succ k ih =>
    rw [hrule k]
    exact mul_pos ih (Real.rpow_pos_of_pos (by linarith) _)

/-- Uniform bound on the adaptive stepsizes. -/
lemma rho_le (X : Set (EuclideanSpace ℝ (Fin n))) (hX_bdd : Bornology.IsBounded X)
    (x ξ : ℕ → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → ℝ) (a δ C₂ : ℝ)
    (ha : 1 < a) (hδ : 0 < δ) (hρ0 : 0 < ρ 0) (hxX : ∀ s, x s ∈ X)
    (hrule : ∀ s, ρ (s + 1) = ρ s * a ^ (⟪ξ (s + 1), x s - x (s + 1)⟫_ℝ - δ * ρ s))
    (hξ : ∀ s, ‖ξ s‖ ≤ C₂) :
    ∀ s, ρ s ≤ max (ρ 0) (C₂ * Metric.diam X / δ * a ^ (C₂ * Metric.diam X)) := by
  have hpos := rho_pos x ξ ρ a δ ha hρ0 hrule
  set D := Metric.diam X
  have hC2 : 0 ≤ C₂ := (norm_nonneg _).trans (hξ 0)
  have hD : 0 ≤ D := Metric.diam_nonneg
  intro s
  induction s with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [hrule k]
    have hin : ⟪ξ (k + 1), x k - x (k + 1)⟫_ℝ ≤ C₂ * D := by
      refine (real_inner_le_norm _ _).trans ?_
      have : ‖x k - x (k + 1)‖ ≤ D := by
        rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hX_bdd (hxX k) (hxX (k + 1))
      exact mul_le_mul (hξ _) this (norm_nonneg _) hC2
    by_cases hk : C₂ * D / δ ≤ ρ k
    · have : C₂ * D ≤ δ * ρ k := by rw [div_le_iff₀ hδ] at hk; linarith
      have h1 : a ^ (⟪ξ (k + 1), x k - x (k + 1)⟫_ℝ - δ * ρ k) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ha.le (by linarith)
      calc ρ k * a ^ (⟪ξ (k + 1), x k - x (k + 1)⟫_ℝ - δ * ρ k) ≤ ρ k * 1 :=
            mul_le_mul_of_nonneg_left h1 (hpos k).le
        _ ≤ _ := by rw [mul_one]; exact ih
    · replace hk := (not_le.1 hk)
      have h1 : a ^ (⟪ξ (k + 1), x k - x (k + 1)⟫_ℝ - δ * ρ k) ≤ a ^ (C₂ * D) :=
        Real.rpow_le_rpow_of_exponent_le ha.le (by nlinarith [hpos k])
      calc ρ k * a ^ (⟪ξ (k + 1), x k - x (k + 1)⟫_ℝ - δ * ρ k) ≤ C₂ * D / δ * a ^ (C₂ * D) :=
            mul_le_mul hk.le h1 (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ ≤ _ := le_max_right _ _


/-- Step 2 of the proof of Theorem 2 on one path, assuming the subdifferentials are nonempty. -/
lemma step2_path (F : EuclideanSpace ℝ (Fin n) → ℝ) (U X : Set (EuclideanSpace ℝ (Fin n)))
    (x ξ : ℕ → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → ℝ) (a δ C₂ : ℝ)
    (xstar : EuclideanSpace ℝ (Fin n)) (hxstar : ∀ y ∈ X, F xstar ≤ F y) (hXU : X ⊆ U)
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (ha : 1 < a) (hδ : 0 < δ) (hρ0 : 0 < ρ 0) (hx0 : x 0 ∈ X)
    (hrec : ∀ s, x (s + 1) = NumStochOpt.QuasiFejer.projX X (x s - ρ s • ξ s))
    (hrule : ∀ s, ρ (s + 1) = ρ s * a ^ (⟪ξ (s + 1), x s - x (s + 1)⟫_ℝ - δ * ρ s))
    (hξ : ∀ s, ‖ξ s‖ ≤ C₂) (hsub : ∀ s, (subdiffOn U F (x s)).Nonempty)
    (hsum : Tendsto (fun N => ∑ s ∈ Finset.range N, ρ s) atTop atTop)
    (h1817 : ∃ L, C₂ * L < δ ∧
      ∀ᶠ s in atTop, Metric.infDist (ξ s) (subdiffOn U F (x s)) ≤ L) :
    Tendsto ρ atTop (𝓝 0) := by
  obtain ⟨L, hL, hev⟩ := h1817
  have hpos := rho_pos x ξ ρ a δ ha hρ0 hrule
  have hxX := iter_mem X hX_ne hX_closed hX_conv x ξ ρ hx0 hrec
  have hC2 : 0 ≤ C₂ := (norm_nonneg _).trans (hξ 0)
  have hL0 : 0 ≤ L := by
    obtain ⟨s, hs⟩ := hev.exists
    exact Metric.infDist_nonneg.trans hs
  set η := (δ - C₂ * L) / (2 * (C₂ + 1)) with hη
  have hη0 : 0 < η := div_pos (by linarith) (by linarith)
  set L' := L + η
  have hκ : C₂ * L' < δ := by
    have : C₂ * η ≤ (δ - C₂ * L) / 2 := by
      rw [hη, mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    simp only [L']; nlinarith
  set κ := δ - C₂ * L'
  have hκ0 : 0 < κ := by simp only [κ]; linarith
  have hloga : 0 < Real.log a := Real.log_pos ha
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hev
  have hstep := fun s => (eq_18_18_step_bound X x ξ ρ C₂ hX_ne hX_closed hX_conv hx0 hrec
    (fun s => (hpos s).le) hξ s)
  -- exponent bound
  have hexp : ∀ s ≥ s₀, ⟪ξ (s + 1), x s - x (s + 1)⟫_ℝ - δ * ρ s ≤
      F (x s) - F (x (s + 1)) - κ * ρ s := by
    intro s hs
    have hd : Metric.infDist (ξ (s + 1)) (subdiffOn U F (x (s + 1))) < L' := by
      have := hs₀ (s + 1) (by omega); simp only [L']; linarith
    obtain ⟨h, hh, hdist⟩ := (Metric.infDist_lt_iff (hsub (s + 1))).1 hd
    have hsg := hh (x s) (hXU (hxX s))
    have e1 : ⟪ξ (s + 1), x s - x (s + 1)⟫_ℝ =
        ⟪h, x s - x (s + 1)⟫_ℝ + ⟪ξ (s + 1) - h, x s - x (s + 1)⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    have e2 : ⟪ξ (s + 1) - h, x s - x (s + 1)⟫_ℝ ≤ L' * (ρ s * C₂) := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [← dist_eq_norm, norm_sub_rev]
      exact mul_le_mul hdist.le ((hstep s).1.trans (hstep s).2) (norm_nonneg _)
        (by simp only [L']; linarith)
    simp only [κ]
    nlinarith
  -- potential
  set Φ := fun s => Real.log (ρ s) + F (x s) * Real.log a with hΦ
  have hΦstep : ∀ s ≥ s₀, Φ (s + 1) ≤ Φ s - κ * Real.log a * ρ s := by
    intro s hs
    simp only [Φ]
    rw [hrule s, Real.log_mul (hpos s).ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)]
    have := mul_le_mul_of_nonneg_right (hexp s hs) hloga.le
    nlinarith
  have hΦN : ∀ N ≥ s₀, Φ N ≤ Φ s₀ + κ * Real.log a * ∑ s ∈ Finset.range s₀, ρ s
      - κ * Real.log a * ∑ s ∈ Finset.range N, ρ s := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => linarith
    | succ N hN ih =>
      rw [Finset.sum_range_succ]
      have := hΦstep N hN
      nlinarith
  have hlog : Tendsto (fun N => Real.log (ρ N)) atTop atBot := by
    have hlim : Tendsto (fun N => (Φ s₀ + κ * Real.log a * ∑ s ∈ Finset.range s₀, ρ s
        - F xstar * Real.log a) + (-(κ * Real.log a)) * ∑ s ∈ Finset.range N, ρ s)
        atTop atBot := by
      apply tendsto_atBot_add_const_left
      exact hsum.const_mul_atTop_of_neg (by nlinarith)
    refine tendsto_atBot_mono' atTop ?_ hlim
    filter_upwards [eventually_ge_atTop s₀] with N hN
    have h1 := hΦN N hN
    have h2 : F xstar * Real.log a ≤ F (x N) * Real.log a :=
      mul_le_mul_of_nonneg_right (hxstar _ (hxX N)) hloga.le
    simp only [Φ] at h1
    linarith
  have := Real.tendsto_exp_atBot.comp hlog
  refine this.congr (fun N => ?_)
  simp [Real.exp_log (hpos N)]

end SQGAux


open Filter Topology
open scoped InnerProductSpace

namespace SQGAux
open NumStochOpt.Stepsize

variable {n : ℕ}

lemma jensen_avg (F : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hF_conv : ConvexOn ℝ U F) (x : ℕ → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → ℝ)
    (hxU : ∀ s, x s ∈ U) (hpos : ∀ s, 0 < ρ s) (N : ℕ) :
    (∑ s ∈ Finset.range (N + 1), ρ s) * F (weightedAvg ρ x N) ≤
      ∑ s ∈ Finset.range (N + 1), ρ s * F (x s) := by
  set P := ∑ s ∈ Finset.range (N + 1), ρ s
  have hP : 0 < P := Finset.sum_pos (fun s _ => hpos s) (by simp)
  have h := hF_conv.map_sum_le (t := Finset.range (N + 1)) (w := fun s => ρ s / P) (p := x)
    (fun s _ => (div_pos (hpos s) hP).le) (by rw [← Finset.sum_div]; exact div_self hP.ne')
    (fun s _ => hxU s)
  have e : weightedAvg ρ x N = ∑ s ∈ Finset.range (N + 1), (ρ s / P) • x s := by
    unfold weightedAvg
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul, div_eq_inv_mul]
  rw [e]
  calc P * F (∑ s ∈ Finset.range (N + 1), (ρ s / P) • x s)
      ≤ P * ∑ s ∈ Finset.range (N + 1), (ρ s / P) • F (x s) :=
        mul_le_mul_of_nonneg_left h hP.le
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_eq_mul]; field_simp

lemma weight_sum (ρ : ℕ → ℝ) (N : ℕ) :
    ∑ ℓ ∈ Finset.range (N + 1), ρ (ℓ - 1) = ρ 0 + ∑ ℓ ∈ Finset.range N, ρ ℓ := by
  rw [Finset.sum_range_succ']
  simp [add_comm]

/-- Final deterministic assembly on one path. -/
lemma final_path (F : EuclideanSpace ℝ (Fin n) → ℝ) (U X : Set (EuclideanSpace ℝ (Fin n)))
    (hF_conv : ConvexOn ℝ U F) (hXU : X ⊆ U)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → ℝ) (xstar : EuclideanSpace ℝ (Fin n))
    (C₁ C₂ bbar K : ℝ) (β Dd : ℕ → ℝ) (hC₁ : 0 ≤ C₁)
    (hxX : ∀ s, x s ∈ X) (hdist : ∀ s, ‖x s - xstar‖ ≤ C₁)
    (hpos : ∀ s, 0 < ρ s)
    (hsum : Tendsto (fun N => ∑ s ∈ Finset.range N, ρ s) atTop atTop)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (hratio : Tendsto (fun s => ρ (s + 1) / ρ s) atTop (𝓝 1))
    (hbasic : ∀ s, 2 * ρ s * (F (x s) - F xstar) ≤
      ‖x s - xstar‖ ^ 2 - ‖x (s + 1) - xstar‖ ^ 2 + ρ s ^ 2 * C₂ ^ 2
        + 2 * ρ s * β s * C₁ - 2 * ρ s * Dd s)
    (hβ : ∀ ε > 0, ∀ᶠ s in atTop, β s ≤ bbar + ε)
    (hDd : ∀ s, |Dd s| ≤ K)
    (hkr : ∀ ε > 0, ∀ᶠ N in atTop, |∑ s ∈ Finset.range (N + 1), ρ (s - 1) * Dd s| ≤
      ε * ∑ ℓ ∈ Finset.range (N + 1), ρ (ℓ - 1)) :
    ∀ ε > 0, ∀ᶠ N in atTop, F (weightedAvg ρ x N) - F xstar ≤ bbar * C₁ + ε := by
  intro ε hε
  set η := ε / (C₁ + 4) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hP : ∀ N, 0 < ∑ s ∈ Finset.range (N + 1), ρ s :=
    fun N => Finset.sum_pos (fun s _ => hpos s) (by simp)
  have hsum1 : Tendsto (fun N => ∑ s ∈ Finset.range (N + 1), ρ s) atTop atTop :=
    hsum.comp (tendsto_add_atTop_nat 1)
  have hcN := fun {w u : ℕ → ℝ} {c : ℝ} (hw : ∀ s, 0 ≤ w s)
      (hW : Tendsto (fun N => ∑ s ∈ Finset.range N, w s) atTop atTop)
      (hu : ∀ ε > 0, ∀ᶠ s in atTop, u s ≤ c + ε) (ε : ℝ) (hε : ε > 0) =>
    tendsto_add_atTop_nat 1 |>.eventually (cesaro_upper hw hW hu ε hε)
  -- (i)
  have h1 : ∀ᶠ N in atTop, C₁ ^ 2 ≤ η * ∑ s ∈ Finset.range (N + 1), ρ s := by
    filter_upwards [hsum1.eventually_ge_atTop (C₁ ^ 2 / η)] with N hN
    rw [div_le_iff₀ hη0] at hN; linarith
  -- (ii)
  have hρu : ∀ e > 0, ∀ᶠ s in atTop, ρ s ≤ 0 + e := by
    intro e he
    filter_upwards [(hρlim.eventually (gt_mem_nhds (show (0:ℝ) < e from he)))] with s hs
    linarith
  have h2 := hcN (fun s => (hpos s).le) hsum hρu (η / (C₂ ^ 2 + 1)) (by positivity)
  -- (iii)
  have h3 := hcN (fun s => (hpos s).le) hsum hβ η hη0
  -- (iv a): ratio part
  set u := fun s => K * |1 - ρ (s - 1) / ρ s| with hu
  have hinv : Tendsto (fun t => ρ t / ρ (t + 1)) atTop (𝓝 1) := by
    have := hratio.inv₀ (by norm_num)
    simpa [inv_div] using this
  have huu : ∀ e > 0, ∀ᶠ s in atTop, u s ≤ 0 + e := by
    intro e he
    have hK : 0 ≤ K := (abs_nonneg _).trans (hDd 0)
    have h' : Tendsto (fun t => K * |1 - ρ t / ρ (t + 1)|) atTop (𝓝 (K * |1 - 1|)) :=
      ((tendsto_const_nhds.sub hinv).abs).const_mul K
    simp only [sub_self, abs_zero, mul_zero] at h'
    have := (h'.eventually (gt_mem_nhds he))
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 this
    filter_upwards [eventually_ge_atTop (t₀ + 1)] with s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have := ht₀ t (by omega)
    simp only [u, Nat.add_sub_cancel]
    linarith
  have h4 := hcN (fun s => (hpos s).le) hsum huu η hη0
  have h5 := hkr η hη0
  filter_upwards [h1, h2, h3, h4, h5] with N h1 h2 h3 h4 h5
  set P := ∑ s ∈ Finset.range (N + 1), ρ s
  have hPpos := hP N
  -- sum the basic inequality
  have hsumb : ∑ s ∈ Finset.range (N + 1), 2 * ρ s * (F (x s) - F xstar) ≤
      ‖x 0 - xstar‖ ^ 2 - ‖x (N + 1) - xstar‖ ^ 2
        + C₂ ^ 2 * ∑ s ∈ Finset.range (N + 1), ρ s * ρ s
        + 2 * C₁ * ∑ s ∈ Finset.range (N + 1), ρ s * β s
        - 2 * ∑ s ∈ Finset.range (N + 1), ρ s * Dd s := by
    clear h1 h2 h3 h4 h5 hPpos
    induction N with
    | zero => simpa [sq, mul_comm, mul_assoc, mul_left_comm] using hbasic 0
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun s => ρ s * ρ s),
        Finset.sum_range_succ (fun s => ρ s * β s), Finset.sum_range_succ (fun s => ρ s * Dd s)]
      have := hbasic (N + 1)
      nlinarith
  have hjen := jensen_avg F U hF_conv x ρ (fun s => hXU (hxX s)) hpos N
  have hlin : ∑ s ∈ Finset.range (N + 1), 2 * ρ s * (F (x s) - F xstar)
      = 2 * (∑ s ∈ Finset.range (N + 1), ρ s * F (x s)) - 2 * P * F xstar := by
    simp only [P, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_; ring
  -- martingale part
  have hsplit : ∑ s ∈ Finset.range (N + 1), ρ s * Dd s =
      ∑ s ∈ Finset.range (N + 1), ρ (s - 1) * Dd s
        + ∑ s ∈ Finset.range (N + 1), (ρ s - ρ (s - 1)) * Dd s := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => ?_; ring
  have hdiff : |∑ s ∈ Finset.range (N + 1), (ρ s - ρ (s - 1)) * Dd s| ≤
      ∑ s ∈ Finset.range (N + 1), ρ s * u s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have hρs := hpos s
    have e : ρ s - ρ (s - 1) = ρ s * (1 - ρ (s - 1) / ρ s) := by field_simp
    rw [abs_mul, e, abs_mul, abs_of_pos hρs]
    simp only [u]
    have := hDd s
    have h0 : 0 ≤ |1 - ρ (s - 1) / ρ s| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hρs.le h0)]
  have hA : ∑ ℓ ∈ Finset.range (N + 1), ρ (ℓ - 1) ≤ 2 * P := by
    rw [weight_sum]
    have h0 : ρ 0 ≤ P := Finset.single_le_sum (fun s _ => (hpos s).le) (by simp)
    have h00 : ∑ ℓ ∈ Finset.range N, ρ ℓ ≤ P := by
      simp only [P]; rw [Finset.sum_range_succ]; linarith [hpos N]
    linarith
  have hd0 : ‖x 0 - xstar‖ ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdist 0) 2
  have hρρ : C₂ ^ 2 * ∑ s ∈ Finset.range (N + 1), ρ s * ρ s ≤ η * P := by
    have : C₂ ^ 2 * (η / (C₂ ^ 2 + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg C₂]
    calc _ ≤ C₂ ^ 2 * ((0 + η / (C₂ ^ 2 + 1)) * P) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ η * P := by rw [zero_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right this hPpos.le
  have hβ' : C₁ * ∑ s ∈ Finset.range (N + 1), ρ s * β s ≤ C₁ * ((bbar + η) * P) :=
    mul_le_mul_of_nonneg_left h3 hC₁
  have hkr' : -(∑ s ∈ Finset.range (N + 1), ρ (s - 1) * Dd s) ≤ η * (2 * P) := by
    have := neg_le_abs (∑ s ∈ Finset.range (N + 1), ρ (s - 1) * Dd s)
    nlinarith
  have hdiff' := neg_le_abs (∑ s ∈ Finset.range (N + 1), (ρ s - ρ (s - 1)) * Dd s)
  have hfinal : P * (F (weightedAvg ρ x N) - F xstar) ≤ (bbar * C₁ + ε) * P := by
    have hε' : ε = η * (C₁ + 4) := by rw [hη]; field_simp
    rw [hε']
    nlinarith [sq_nonneg ‖x (N + 1) - xstar‖]
  have := le_of_mul_le_mul_left (by linarith [hfinal] : P * (F (weightedAvg ρ x N) - F xstar) ≤ P * (bbar * C₁ + ε)) hPpos
  linarith

end SQGAux


open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace SQGAux
open NumStochOpt.Stepsize

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}

lemma histSigma_mono (x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {s s' t t' : ℕ}
    (hs : s ≤ s') (ht : t ≤ t') : histSigma x ξ s t ≤ histSigma x ξ s' t' := by
  unfold histSigma noiseSigma
  refine sup_le_sup ?_ ?_
  · exact iSup₂_le fun k hk => le_iSup₂_of_le (f := fun k (_ : k ≤ s') =>
      MeasurableSpace.comap (x k) inferInstance) k (hk.trans hs) le_rfl
  · exact iSup₂_le fun k hk => le_iSup₂_of_le (f := fun k (_ : k < t') =>
      MeasurableSpace.comap (ξ k) inferInstance) k (lt_of_lt_of_le hk ht) le_rfl

lemma histSigma_le (x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hx : ∀ s, Measurable (x s))
    (hξ : ∀ s, Measurable (ξ s)) (s t : ℕ) : histSigma x ξ s t ≤ mΩ :=
  sup_le (iSup₂_le fun k _ => (hx k).comap_le) (iSup₂_le fun k _ => (hξ k).comap_le)

lemma meas_x (x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {k s t : ℕ} (hk : k ≤ s) :
    Measurable[histSigma x ξ s t] (x k) :=
  Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le (f := fun k (_ : k ≤ s) =>
      MeasurableSpace.comap (x k) inferInstance) k hk le_rfl))

lemma meas_ξ (x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {k s t : ℕ} (hk : k < t) :
    Measurable[histSigma x ξ s t] (ξ k) :=
  Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le (f := fun k (_ : k < t) =>
      MeasurableSpace.comap (ξ k) inferInstance) k hk le_rfl))

/-- The filtration `B_s`. -/
def histFilt (x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hx : ∀ s, Measurable (x s))
    (hξ : ∀ s, Measurable (ξ s)) : Filtration ℕ mΩ where
  seq s := histSigma x ξ s s
  mono' _ _ h := histSigma_mono x ξ h h
  le' s := histSigma_le x ξ hx hξ s s

lemma meas_rho (x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → Ω → ℝ) (a δ ρ₀ : ℝ)
    (hρ0 : ∀ ω, ρ 0 ω = ρ₀)
    (hrule : ∀ s ω, ρ (s + 1) ω =
      ρ s ω * a ^ (⟪ξ (s + 1) ω, x s ω - x (s + 1) ω⟫_ℝ - δ * ρ s ω)) :
    ∀ s, Measurable[histSigma x ξ s (s + 1)] (ρ s) := by
  intro s
  induction s with
  | zero =>
    have : ρ 0 = fun _ => ρ₀ := funext hρ0
    rw [this]; exact measurable_const
  | succ k ih =>
    have : ρ (k + 1) = fun ω =>
        ρ k ω * a ^ (⟪ξ (k + 1) ω, x k ω - x (k + 1) ω⟫_ℝ - δ * ρ k ω) := funext (hrule k)
    rw [this]
    have hρk : Measurable[histSigma x ξ (k + 1) (k + 1 + 1)] (ρ k) :=
      ih.mono (histSigma_mono x ξ (Nat.le_succ k) (Nat.le_succ _)) le_rfl
    have h1 : Measurable[histSigma x ξ (k + 1) (k + 1 + 1)] (ξ (k + 1)) :=
      meas_ξ x ξ (by omega)
    have h2 : Measurable[histSigma x ξ (k + 1) (k + 1 + 1)] (x k) := meas_x x ξ (by omega)
    have h3 : Measurable[histSigma x ξ (k + 1) (k + 1 + 1)] (x (k + 1)) := meas_x x ξ le_rfl
    exact hρk.mul (measurable_const.pow ((h1.inner (h2.sub h3)).sub (measurable_const.mul hρk)))


lemma sum_w_div_sq (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s) (hw0 : 0 < w 0) (N : ℕ) :
    ∑ s ∈ Finset.range N, w s / (∑ ℓ ∈ Finset.range (s + 1), w ℓ) ^ 2 ≤ 2 / w 0 := by
  have key : ∀ N, ∑ s ∈ Finset.range (N + 1), w s / (∑ ℓ ∈ Finset.range (s + 1), w ℓ) ^ 2 ≤
      2 / w 0 - 1 / ∑ ℓ ∈ Finset.range (N + 1), w ℓ := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.sum_range_one]
      have e1 : w 0 / w 0 ^ 2 = 1 / w 0 := by field_simp
      have e2 : (2:ℝ) / w 0 - 1 / w 0 = 1 / w 0 := by ring
      rw [e1, e2]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      set A := ∑ ℓ ∈ Finset.range (N + 1), w ℓ
      have hA : 0 < A := lt_of_lt_of_le hw0
        (Finset.single_le_sum (f := w) (fun s _ => hw s) (by simp))
      have e : ∑ ℓ ∈ Finset.range (N + 1 + 1), w ℓ = A + w (N + 1) := Finset.sum_range_succ _ _
      rw [e]
      have hw1 := hw (N + 1)
      have k2 : w (N + 1) / (A + w (N + 1)) ^ 2 ≤ 1 / A - 1 / (A + w (N + 1)) := by
        rw [div_sub_div _ _ hA.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ w (N + 1) * A * w (N + 1) := by positivity
        nlinarith
      linarith
  cases N with
  | zero => simp; positivity
  | succ N =>
    have := key N
    have : 0 < ∑ ℓ ∈ Finset.range (N + 1), w ℓ := lt_of_lt_of_le hw0
        (Finset.single_le_sum (f := w) (fun s _ => hw s) (by simp))
    have : 0 < 1 / ∑ ℓ ∈ Finset.range (N + 1), w ℓ := by positivity
    linarith

lemma integrable_of_bdd (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (h : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using h)

lemma mart_kron (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w Y : ℕ → Ω → ℝ) (ρ₀ R K : ℝ) (hρ₀ : 0 < ρ₀)
    (hw_meas : ∀ s, Measurable[ℱ s] (w s)) (hY_meas : ∀ s, Measurable[ℱ (s + 1)] (Y s))
    (hw0 : ∀ ω, w 0 ω = ρ₀) (hw_nn : ∀ s ω, 0 ≤ w s ω)
    (hwR : ∀ᵐ ω ∂μ, ∀ s, w s ω ≤ R) (hY : ∀ᵐ ω ∂μ, ∀ s, |Y s ω| ≤ K)
    (hA : ∀ᵐ ω ∂μ, Tendsto (fun N => ∑ ℓ ∈ Finset.range (N + 1), w ℓ ω) atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N in atTop,
      |∑ s ∈ Finset.range (N + 1), w s ω * (Y s ω - μ[Y s | ℱ s] ω)| ≤
        ε * ∑ ℓ ∈ Finset.range (N + 1), w ℓ ω := by
  obtain ⟨ω₀, hω₀Y, hω₀R⟩ := (hY.and hwR).exists
  have hK : 0 ≤ K := (abs_nonneg _).trans (hω₀Y 0)
  have hR : 0 ≤ R := (hw_nn 0 ω₀).trans (hω₀R 0)
  set A : ℕ → Ω → ℝ := fun s ω => ∑ ℓ ∈ Finset.range (s + 1), w ℓ ω with hAdef
  have hwA : ∀ s ω, w s ω ≤ A s ω := fun s ω =>
    Finset.single_le_sum (f := fun ℓ => w ℓ ω) (fun ℓ _ => hw_nn ℓ ω) (by simp)
  have hApos : ∀ s ω, 0 < A s ω := fun s ω => lt_of_lt_of_le (by rw [hw0]; exact hρ₀)
    (Finset.single_le_sum (f := fun ℓ => w ℓ ω) (fun ℓ _ => hw_nn ℓ ω) (by simp))
  set Dd : ℕ → Ω → ℝ := fun s => Y s - μ[Y s | ℱ s] with hDddef
  set q : ℕ → Ω → ℝ := fun s ω => w s ω / A s ω with hqdef
  set d : ℕ → Ω → ℝ := fun s => q s * Dd s with hddef
  set M : ℕ → Ω → ℝ := fun N ω => ∑ s ∈ Finset.range N, d s ω with hMdef
  have hA_meas : ∀ s, Measurable[ℱ s] (A s) := fun s =>
    Finset.measurable_sum _ (fun ℓ hℓ => (hw_meas ℓ).mono
      (ℱ.mono (by simp at hℓ; omega)) le_rfl)
  have hq_meas : ∀ s, Measurable[ℱ s] (q s) := fun s => (hw_meas s).div (hA_meas s)
  have hY_int : ∀ s, Integrable (Y s) μ := fun s =>
    integrable_of_bdd μ ((hY_meas s).mono (ℱ.le _) le_rfl) (by filter_upwards [hY] with ω h using h s)
  have hCE_bdd : ∀ s, ∀ᵐ ω ∂μ, |μ[Y s | ℱ s] ω| ≤ K := fun s =>
    ae_bdd_abs_condExp_of_ae_bdd_abs (by filter_upwards [hY] with ω h using h s)
  have hDd_meas : ∀ s, Measurable[ℱ (s + 1)] (Dd s) := fun s =>
    (hY_meas s).sub (stronglyMeasurable_condExp.measurable.mono (ℱ.mono (Nat.le_succ s)) le_rfl)
  have hDd_bdd : ∀ᵐ ω ∂μ, ∀ s, |Dd s ω| ≤ 2 * K := by
    filter_upwards [hY, ae_all_iff.2 hCE_bdd] with ω h1 h2' s
    have h2 := h2' s
    simp only [Dd, Pi.sub_apply]
    have := h1 s
    calc |Y s ω - μ[Y s | ℱ s] ω| ≤ |Y s ω| + |μ[Y s | ℱ s] ω| := abs_sub _ _
      _ ≤ 2 * K := by linarith
  have hDd_int : ∀ s, Integrable (Dd s) μ := fun s =>
    integrable_of_bdd μ ((hDd_meas s).mono (ℱ.le _) le_rfl)
      (by filter_upwards [hDd_bdd] with ω h using h s)
  have hq_bdd : ∀ s ω, 0 ≤ q s ω ∧ q s ω ≤ 1 := fun s ω =>
    ⟨div_nonneg (hw_nn s ω) (hApos s ω).le, (div_le_one (hApos s ω)).2 (hwA s ω)⟩
  have hd_meas : ∀ s, Measurable[ℱ (s + 1)] (d s) := fun s =>
    ((hq_meas s).mono (ℱ.mono (Nat.le_succ s)) le_rfl).mul (hDd_meas s)
  have hd_bdd : ∀ᵐ ω ∂μ, ∀ s, |d s ω| ≤ 2 * K := by
    filter_upwards [hDd_bdd] with ω h s
    simp only [d, Pi.mul_apply, abs_mul]
    have := hq_bdd s ω
    rw [abs_of_nonneg this.1]
    nlinarith [h s, abs_nonneg (Dd s ω)]
  have hd_int : ∀ s, Integrable (d s) μ := fun s =>
    integrable_of_bdd μ ((hd_meas s).mono (ℱ.le _) le_rfl)
      (by filter_upwards [hd_bdd] with ω h using h s)
  have hM_meas : ∀ N, Measurable[ℱ N] (M N) := fun N =>
    Finset.measurable_sum _ (fun s hs => (hd_meas s).mono
      (ℱ.mono (by simp at hs; omega)) le_rfl)
  have hM_bdd : ∀ᵐ ω ∂μ, ∀ N, |M N ω| ≤ N * (2 * K) := by
    filter_upwards [hd_bdd] with ω h N
    simp only [M]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ Finset.range N, |d s ω| ≤ ∑ s ∈ Finset.range N, 2 * K :=
          Finset.sum_le_sum fun s _ => h s
      _ = N * (2 * K) := by simp
  have hM_int : ∀ N, Integrable (M N) μ := fun N =>
    integrable_of_bdd μ ((hM_meas N).mono (ℱ.le _) le_rfl)
      (by filter_upwards [hM_bdd] with ω h using h N)
  have hd_ce : ∀ s, μ[d s | ℱ s] =ᵐ[μ] 0 := by
    intro s
    have h1 : μ[d s | ℱ s] =ᵐ[μ] q s * μ[Dd s | ℱ s] :=
      condExp_mul_of_stronglyMeasurable_left (hq_meas s).stronglyMeasurable (hd_int s) (hDd_int s)
    have h2 : μ[Dd s | ℱ s] =ᵐ[μ] 0 := by
      have := condExp_sub (hY_int s) (integrable_condExp (m := ℱ s) (f := Y s)) (ℱ s) (μ := μ)
      rw [condExp_of_stronglyMeasurable (ℱ.le s) stronglyMeasurable_condExp integrable_condExp]
        at this
      filter_upwards [this] with ω h
      simp only [Dd]
      rw [h]; simp
    filter_upwards [h1, h2] with ω h1 h2
    rw [h1]; simp [h2]
  have hdiff : ∀ i, M (i + 1) - M i = d i := by
    intro i; funext ω; simp [M, Finset.sum_range_succ]
  have hmart : Martingale M ℱ μ :=
    martingale_of_condExp_sub_eq_zero_nat (fun N => (hM_meas N).stronglyMeasurable) hM_int
      (fun i => by rw [hdiff i]; exact hd_ce i)
  -- orthogonality
  have hMd_int : ∀ N, Integrable (M N * d N) μ := fun N =>
    integrable_of_bdd μ (((hM_meas N).mono (ℱ.le _) le_rfl).mul ((hd_meas N).mono (ℱ.le _) le_rfl))
      (C := N * (2 * K) * (2 * K)) (by
        filter_upwards [hM_bdd, hd_bdd] with ω h1 h2
        simp only [Pi.mul_apply, abs_mul]
        exact mul_le_mul (h1 N) (h2 N) (abs_nonneg _) (by positivity))
  have horth : ∀ N, ∫ ω, (M N * d N) ω ∂μ = 0 := by
    intro N
    rw [← integral_condExp (ℱ.le N)]
    have h1 : μ[M N * d N | ℱ N] =ᵐ[μ] M N * μ[d N | ℱ N] :=
      condExp_mul_of_stronglyMeasurable_left (hM_meas N).stronglyMeasurable (hMd_int N) (hd_int N)
    have h2 : μ[M N * d N | ℱ N] =ᵐ[μ] 0 := by
      filter_upwards [h1, hd_ce N] with ω h1 h2
      rw [h1]; simp [h2]
    rw [integral_congr_ae h2]; simp
  have hsq_int : ∀ N, Integrable (fun ω => (M N ω) ^ 2) μ := fun N =>
    integrable_of_bdd μ (((hM_meas N).mono (ℱ.le _) le_rfl).pow_const 2)
      (C := (N * (2 * K)) ^ 2) (by
        filter_upwards [hM_bdd] with ω h1
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1 N) 2)
  have hdsq_int : ∀ s, Integrable (fun ω => (d s ω) ^ 2) μ := fun s =>
    integrable_of_bdd μ (((hd_meas s).mono (ℱ.le _) le_rfl).pow_const 2)
      (C := (2 * K) ^ 2) (by
        filter_upwards [hd_bdd] with ω h1
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1 s) 2)
  have hL2 : ∀ N, ∫ ω, (M N ω) ^ 2 ∂μ = ∑ s ∈ Finset.range N, ∫ ω, (d s ω) ^ 2 ∂μ := by
    intro N
    induction N with
    | zero => simp [M]
    | succ N ih =>
      have e : (fun ω => (M (N + 1) ω) ^ 2) =
          fun ω => ((M N ω) ^ 2 + 2 * (M N * d N) ω) + (d N ω) ^ 2 := by
        funext ω; simp only [M, Finset.sum_range_succ, Pi.mul_apply]; ring
      rw [e]
      have h1 : ∫ ω, ((M N ω) ^ 2 + 2 * (M N * d N) ω) + (d N ω) ^ 2 ∂μ =
          ∫ ω, ((M N ω) ^ 2 + 2 * (M N * d N) ω) ∂μ + ∫ ω, (d N ω) ^ 2 ∂μ :=
        integral_add ((hsq_int N).add ((hMd_int N).const_mul 2)) (hdsq_int N)
      have h2 : ∫ ω, ((M N ω) ^ 2 + 2 * (M N * d N) ω) ∂μ =
          ∫ ω, (M N ω) ^ 2 ∂μ + ∫ ω, 2 * (M N * d N) ω ∂μ :=
        integral_add (hsq_int N) ((hMd_int N).const_mul 2)
      rw [h1, h2, integral_const_mul, horth N, ih, Finset.sum_range_succ]
      ring
  set B := 4 * K ^ 2 * R * (2 / ρ₀) with hB
  have hpath : ∀ᵐ ω ∂μ, ∀ N, ∑ s ∈ Finset.range N, (d s ω) ^ 2 ≤ B := by
    filter_upwards [hDd_bdd, hwR] with ω h1 h2 N
    have hs := sum_w_div_sq (fun s => w s ω) (fun s => hw_nn s ω) (by rw [hw0]; exact hρ₀) N
    rw [hw0] at hs
    calc ∑ s ∈ Finset.range N, (d s ω) ^ 2
        ≤ ∑ s ∈ Finset.range N, 4 * K ^ 2 * R * (w s ω / (A s ω) ^ 2) := by
          refine Finset.sum_le_sum fun s _ => ?_
          simp only [d, Pi.mul_apply, q]
          have hA := hApos s ω
          have hw := hw_nn s ω
          have hD : (Dd s ω) ^ 2 ≤ (2 * K) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 s) 2
          have hq2 : (w s ω / A s ω) ^ 2 ≤ R * (w s ω / (A s ω) ^ 2) := by
            rw [div_pow, mul_div_assoc', sq (w s ω)]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h2 s) hw) (by positivity)
          calc (w s ω / A s ω * Dd s ω) ^ 2 = (w s ω / A s ω) ^ 2 * (Dd s ω) ^ 2 := by ring
            _ ≤ (R * (w s ω / (A s ω) ^ 2)) * (2 * K) ^ 2 :=
                mul_le_mul hq2 hD (sq_nonneg _) (by positivity)
            _ = _ := by ring
      _ = 4 * K ^ 2 * R * ∑ s ∈ Finset.range N, w s ω / (A s ω) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ B := mul_le_mul_of_nonneg_left hs (by positivity)
  have hL2bd : ∀ N, ∫ ω, (M N ω) ^ 2 ∂μ ≤ B := by
    intro N
    rw [hL2 N, ← integral_finsetSum _ (fun s _ => hdsq_int s)]
    calc ∫ ω, ∑ s ∈ Finset.range N, (d s ω) ^ 2 ∂μ ≤ ∫ _ω, B ∂μ :=
          integral_mono_ae (integrable_finsetSum _ (fun s _ => hdsq_int s))
            (integrable_const B) (by filter_upwards [hpath] with ω h using h N)
      _ = B := by simp
  have hL1 : ∀ N, eLpNorm (M N) 1 μ ≤ ((1 + B).toNNReal : ℝ≥0∞) := by
    intro N
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc ∫⁻ ω, ‖M N ω‖ₑ ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (1 + (M N ω) ^ 2) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [← ofReal_norm, Real.norm_eq_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [abs_nonneg (M N ω), sq_abs (M N ω)]
      _ = ENNReal.ofReal (∫ ω, (1 + (M N ω) ^ 2) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).add (hsq_int N))
            (Eventually.of_forall fun ω => by show (0:ℝ) ≤ 1 + (M N ω) ^ 2; positivity)).symm
      _ ≤ ENNReal.ofReal (1 + B) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add (integrable_const 1) (hsq_int N)]
          simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
          linarith [hL2bd N]
      _ = _ := rfl
  have hconv := hmart.submartingale.ae_tendsto_limitProcess hL1
  filter_upwards [hconv, hA] with ω hc hAω
  intro ε hε
  have hk := kronecker (A := fun s => A s ω) (c := fun s => w s ω * Dd s ω)
    (fun s => hApos s ω) (fun s t hst => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun ℓ _ _ => hw_nn ℓ ω)) hAω
    (L := ℱ.limitProcess M μ ω) (by
      refine hc.congr fun N => ?_
      simp only [M, d, q, Pi.mul_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring) ε hε
  filter_upwards [hk] with N hN
  simpa [Dd] using hN

end SQGAux


open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace SQGAux
open NumStochOpt.Stepsize

variable {n : ℕ}

lemma avg_mem (X : Set (EuclideanSpace ℝ (Fin n))) (hX_conv : Convex ℝ X)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → ℝ) (hxX : ∀ s, x s ∈ X)
    (hpos : ∀ s, 0 < ρ s) (N : ℕ) : weightedAvg ρ x N ∈ X := by
  set P := ∑ s ∈ Finset.range (N + 1), ρ s
  have hP : 0 < P := Finset.sum_pos (fun s _ => hpos s) (by simp)
  have e : weightedAvg ρ x N = ∑ s ∈ Finset.range (N + 1), (ρ s / P) • x s := by
    unfold weightedAvg
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul, div_eq_inv_mul]
  rw [e]
  exact hX_conv.sum_mem (fun s _ => (div_pos (hpos s) hP).le)
    (by rw [← Finset.sum_div]; exact div_self hP.ne') (fun s _ => hxX s)

lemma basic_path (F : EuclideanSpace ℝ (Fin n) → ℝ) (U X : Set (EuclideanSpace ℝ (Fin n)))
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (x ξ g b : ℕ → EuclideanSpace ℝ (Fin n)) (ρ m : ℕ → ℝ) (xstar : EuclideanSpace ℝ (Fin n))
    (C₁ C₂ : ℝ) (hxstarX : xstar ∈ X) (hxstarU : xstar ∈ U)
    (hrec : ∀ s, x (s + 1) = NumStochOpt.QuasiFejer.projX X (x s - ρ s • ξ s))
    (hpos : ∀ s, 0 < ρ s) (hξ : ∀ s, ‖ξ s‖ ≤ C₂) (hdist : ∀ s, ‖x s - xstar‖ ≤ C₁)
    (hg : ∀ s, g s ∈ subdiffOn U F (x s)) (hm : ∀ s, m s = ⟪x s - xstar, g s + b s⟫_ℝ) (s : ℕ) :
    2 * ρ s * (F (x s) - F xstar) ≤
      ‖x s - xstar‖ ^ 2 - ‖x (s + 1) - xstar‖ ^ 2 + ρ s ^ 2 * C₂ ^ 2
        + 2 * ρ s * ‖b s‖ * C₁ - 2 * ρ s * (⟪x s - xstar, ξ s⟫_ℝ - m s) := by
  have h1 := basic_ineq X hX_ne hX_closed hX_conv x ξ ρ xstar hxstarX hrec s
  have h2 : ρ s ^ 2 * ‖ξ s‖ ^ 2 ≤ ρ s ^ 2 * C₂ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hξ s) 2) (sq_nonneg _)
  have h3 : F (x s) - F xstar ≤ ⟪x s - xstar, g s⟫_ℝ := by
    have := hg s xstar hxstarU
    have e : ⟪g s, xstar - x s⟫_ℝ = -⟪x s - xstar, g s⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    linarith
  have h4 : -(C₁ * ‖b s‖) ≤ ⟪x s - xstar, b s⟫_ℝ := by
    have := neg_abs_le ⟪x s - xstar, b s⟫_ℝ
    have h5 := abs_real_inner_le_norm (x s - xstar) (b s)
    have h6 : ‖x s - xstar‖ * ‖b s‖ ≤ C₁ * ‖b s‖ := mul_le_mul_of_nonneg_right (hdist s) (norm_nonneg _)
    linarith
  rw [hm s, inner_add_right]
  have hρ := hpos s
  nlinarith

end SQGAux

open SQGAux NumStochOpt.Stepsize in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (U X : Set (EuclideanSpace ℝ (Fin n)))
    (xstar : EuclideanSpace ℝ (Fin n)) (a δ ρ₀ C₁ C₂ bbar : ℝ)
    (x ξ g b : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ρ : ℕ → Ω → ℝ)
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hXU : X ⊆ U)
    (hX_conv : Convex ℝ X) (hX_cpt : IsCompact X) (hF_conv : ConvexOn ℝ U F)
    (hxstar : xstar ∈ X ∧ ∀ y ∈ X, F xstar ≤ F y)
    -- the process (18.2) with the stepsize rule (18.5)
    (ha : 1 < a) (hδ : 0 < δ) (hρ₀ : 0 < ρ₀)
    (hx_meas : ∀ s, Measurable (x s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hx0 : ∀ ω, x 0 ω ∈ X) (hρ0 : ∀ ω, ρ 0 ω = ρ₀)
    (hrec : ∀ s ω, x (s + 1) ω = NumStochOpt.QuasiFejer.projX X (x s ω - ρ s ω • ξ s ω))
    (hrule : ∀ s ω, ρ (s + 1) ω =
      ρ s ω * a ^ (⟪ξ (s + 1) ω, x s ω - x (s + 1) ω⟫_ℝ - δ * ρ s ω))
    -- the stochastic quasigradient condition
    (hg : ∀ s, ∀ᵐ ω ∂μ, g s ω ∈ subdiffOn U F (x s ω))
    (hqg : ∀ s, μ[ξ s | histSigma x ξ s s] =ᵐ[μ] fun ω => g s ω + b s ω)
    -- (18.14)
    (h1814 : Metric.diam X = C₁)
    -- (18.15)
    (h1815 : ∀ᵐ ω ∂μ, ∃ c < C₂, ∀ s, ‖ξ s ω‖ ≤ c)
    -- (18.16)
    (h1816 : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ s in atTop, ‖b s ω‖ ≤ bbar + ε)
    -- (18.17)
    (h1817 : ∀ᵐ ω ∂μ, ∃ L, C₂ * L < δ ∧
      ∀ᶠ s in atTop, Metric.infDist (ξ s ω) (subdiffOn U F (x s ω)) ≤ L) :
    (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ s in atTop,
      F (weightedAvg (fun ℓ => ρ ℓ ω) (fun ℓ => x ℓ ω) s) - F xstar ≤ bbar * C₁ + ε) ∧
    ((∀ᵐ ω ∂μ, Tendsto (fun s => b s ω) atTop (𝓝 0)) →
      ∀ᵐ ω ∂μ,
        Tendsto (fun s => F (weightedAvg (fun ℓ => ρ ℓ ω) (fun ℓ => x ℓ ω) s)) atTop
          (𝓝 (F xstar)) ∧
        ∀ z, MapClusterPt z atTop (fun s => weightedAvg (fun ℓ => ρ ℓ ω) (fun ℓ => x ℓ ω) s) →
          z ∈ X ∧ ∀ y ∈ X, F z ≤ F y) := by
  have hX_ne : X.Nonempty := ⟨xstar, hxstar.1⟩
  have hX_closed := hX_cpt.isClosed
  have hX_bdd := hX_cpt.isBounded
  have hxX : ∀ ω s, x s ω ∈ X := fun ω => iter_mem X hX_ne hX_closed hX_conv
    (fun s => x s ω) (fun s => ξ s ω) (fun s => ρ s ω) (hx0 ω) (fun s => hrec s ω)
  have hpos : ∀ ω s, 0 < ρ s ω := fun ω => rho_pos (fun s => x s ω) (fun s => ξ s ω)
    (fun s => ρ s ω) a δ ha (by rw [hρ0]; exact hρ₀) (fun s => hrule s ω)
  have hC₁ : 0 ≤ C₁ := h1814 ▸ Metric.diam_nonneg
  have hdist : ∀ ω s, ‖x s ω - xstar‖ ≤ C₁ := fun ω s => by
    rw [← dist_eq_norm, ← h1814]; exact Metric.dist_le_diam_of_mem hX_bdd (hxX ω s) hxstar.1
  have hξC : ∀ᵐ ω ∂μ, ∀ s, ‖ξ s ω‖ ≤ C₂ := by
    filter_upwards [h1815] with ω ⟨c, hc, h⟩ s; exact (h s).trans hc.le
  obtain ⟨ω₀, hω₀⟩ := hξC.exists
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (hω₀ 0)
  set ℱ := histFilt x ξ hx_meas hξ_meas with hℱ
  set w : ℕ → Ω → ℝ := fun s ω => ρ (s - 1) ω with hw
  set Y : ℕ → Ω → ℝ := fun s ω => ⟪x s ω - xstar, ξ s ω⟫_ℝ with hY
  set R := max ρ₀ (C₂ * Metric.diam X / δ * a ^ (C₂ * Metric.diam X)) with hR
  have hw_meas : ∀ s, Measurable[ℱ s] (w s) := by
    intro s
    cases s with
    | zero =>
      have : w 0 = fun _ => ρ₀ := funext fun ω => by simp [w, hρ0]
      rw [this]; exact measurable_const
    | succ k =>
      exact (meas_rho x ξ ρ a δ ρ₀ hρ0 hrule k).mono
        (histSigma_mono x ξ (Nat.le_succ k) le_rfl) le_rfl
  have hY_meas : ∀ s, Measurable[ℱ (s + 1)] (Y s) := fun s =>
    ((meas_x x ξ (Nat.le_succ s)).sub measurable_const).inner (meas_ξ x ξ (Nat.lt_succ_self s))
  have hwR : ∀ᵐ ω ∂μ, ∀ s, w s ω ≤ R := by
    filter_upwards [hξC] with ω hξ s
    have := rho_le X hX_bdd (fun s => x s ω) (fun s => ξ s ω) (fun s => ρ s ω) a δ C₂ ha hδ
      (hpos ω 0) (hxX ω) (fun s => hrule s ω) hξ (s - 1)
    simp only [hρ0] at this
    exact this
  have hYb : ∀ᵐ ω ∂μ, ∀ s, |Y s ω| ≤ C₁ * C₂ := by
    filter_upwards [hξC] with ω hξ s
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hdist ω s) (hξ s) (norm_nonneg _) hC₁)
  have hsum : ∀ᵐ ω ∂μ, Tendsto (fun N => ∑ s ∈ Finset.range N, ρ s ω) atTop atTop := by
    filter_upwards [hξC] with ω hξ
    exact thm2_step1_stepsizes_not_summable X (fun s => x s ω) (fun s => ξ s ω) (fun s => ρ s ω)
      a δ C₂ hX_ne hX_closed hX_conv ha hδ (hpos ω 0) (hx0 ω) (fun s => hrec s ω)
      (fun s => hrule s ω) hξ
  have hA : ∀ᵐ ω ∂μ, Tendsto (fun N => ∑ ℓ ∈ Finset.range (N + 1), w ℓ ω) atTop atTop := by
    filter_upwards [hsum] with ω h
    have e : (fun N => ∑ ℓ ∈ Finset.range (N + 1), w ℓ ω) =
        fun N => ρ 0 ω + ∑ ℓ ∈ Finset.range N, ρ ℓ ω :=
      funext fun N => weight_sum (fun ℓ => ρ ℓ ω) N
    rw [e]; exact tendsto_atTop_add_const_left _ _ h
  have hmk := mart_kron ℱ μ w Y ρ₀ R (C₁ * C₂) hρ₀ hw_meas hY_meas (fun ω => by simp [w, hρ0])
    (fun s ω => (hpos ω _).le) hwR hYb hA
  have hCE : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] fun ω => ⟪x s ω - xstar, g s ω + b s ω⟫_ℝ := by
    intro s
    have hξint : Integrable (ξ s) μ := Integrable.of_bound (hξ_meas s).aestronglyMeasurable C₂
      (by filter_upwards [hξC] with ω h using h s)
    have hYint : Integrable (fun ω => innerSL ℝ (x s ω - xstar) (ξ s ω)) μ := by
      exact integrable_of_bdd μ ((hY_meas s).mono (ℱ.le _) le_rfl)
        (by filter_upwards [hYb] with ω h using h s)
    have h1 := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (m := ℱ s)
      (f := fun ω => x s ω - xstar) (g := ξ s)
      ((meas_x x ξ (s := s) (t := s) le_rfl).sub measurable_const).stronglyMeasurable hYint hξint
    have h2 : μ[ξ s | ℱ s] =ᵐ[μ] fun ω => g s ω + b s ω := hqg s
    filter_upwards [h1, h2] with ω h1 h2
    simp only [Y]
    rw [h2] at h1
    exact h1
  have hCEb : ∀ᵐ ω ∂μ, ∀ s, |μ[Y s | ℱ s] ω| ≤ C₁ * C₂ := by
    rw [ae_all_iff]; intro s
    exact ae_bdd_abs_condExp_of_ae_bdd_abs (by filter_upwards [hYb] with ω h using h s)
  -- the per-path core
  have hcore : ∀ᵐ ω ∂μ, ∀ bb : ℝ, (∀ ε > 0, ∀ᶠ s in atTop, ‖b s ω‖ ≤ bb + ε) →
      ∀ ε > 0, ∀ᶠ N in atTop,
        F (weightedAvg (fun ℓ => ρ ℓ ω) (fun ℓ => x ℓ ω) N) - F xstar ≤ bb * C₁ + ε := by
    filter_upwards [hξC, ae_all_iff.2 hCE, ae_all_iff.2 hg, hmk, hsum, h1817, hYb, hCEb]
      with ω hξ hce hgω hmkω hsumω h17 hYω hCEω
    intro bb hbb
    have hρlim := step2_path F U X (fun s => x s ω) (fun s => ξ s ω) (fun s => ρ s ω) a δ C₂
      xstar hxstar.2 hXU hX_ne hX_closed hX_conv ha hδ (hpos ω 0) (hx0 ω) (fun s => hrec s ω)
      (fun s => hrule s ω) hξ (fun s => ⟨g s ω, hgω s⟩) hsumω h17
    have hratio := thm2_step2_stepsize_ratio_to_one X (fun s => x s ω) (fun s => ξ s ω)
      (fun s => ρ s ω) a δ C₂ hX_ne hX_closed hX_conv ha hδ (hpos ω 0) (hx0 ω)
      (fun s => hrec s ω) (fun s => hrule s ω) hξ hρlim
    refine final_path F U X hF_conv hXU (fun s => x s ω) (fun s => ρ s ω) xstar C₁ C₂ bb
      (2 * (C₁ * C₂)) (fun s => ‖b s ω‖) (fun s => Y s ω - μ[Y s | ℱ s] ω) hC₁ (hxX ω)
      (hdist ω) (hpos ω) hsumω hρlim hratio ?_ hbb ?_ ?_
    · intro s
      exact basic_path F U X hX_ne hX_closed hX_conv (fun s => x s ω) (fun s => ξ s ω)
        (fun s => g s ω) (fun s => b s ω) (fun s => ρ s ω) (fun s => μ[Y s | ℱ s] ω) xstar C₁ C₂
        hxstar.1 (hXU hxstar.1) (fun s => hrec s ω) (hpos ω) hξ (hdist ω) hgω hce s
    · intro s
      calc |Y s ω - μ[Y s | ℱ s] ω| ≤ |Y s ω| + |μ[Y s | ℱ s] ω| := abs_sub _ _
        _ ≤ 2 * (C₁ * C₂) := by linarith [hYω s, hCEω s]
    · simpa [w] using hmkω
  refine ⟨?_, ?_⟩
  · filter_upwards [hcore, h1816] with ω hc h16
    exact hc bbar h16
  · intro hb0
    have hF_cont : ContinuousOn F U := hF_conv.continuousOn hU_open
    filter_upwards [hcore, hb0] with ω hc hbω
    have hbb : ∀ ε > 0, ∀ᶠ s in atTop, ‖b s ω‖ ≤ 0 + ε := by
      intro ε hε
      have := (tendsto_zero_iff_norm_tendsto_zero.1 hbω).eventually (gt_mem_nhds hε)
      filter_upwards [this] with s hs; linarith
    have hup := hc 0 hbb
    have hmem : ∀ N, weightedAvg (fun ℓ => ρ ℓ ω) (fun ℓ => x ℓ ω) N ∈ X := fun N =>
      avg_mem X hX_conv (fun ℓ => x ℓ ω) (fun ℓ => ρ ℓ ω) (hxX ω) (hpos ω) N
    have hlim : Tendsto (fun s => F (weightedAvg (fun ℓ => ρ ℓ ω) (fun ℓ => x ℓ ω) s)) atTop
        (𝓝 (F xstar)) := by
      rw [tendsto_order]
      refine ⟨fun c hc => Eventually.of_forall fun N =>
        lt_of_lt_of_le hc (hxstar.2 _ (hmem N)), fun c hc => ?_⟩
      filter_upwards [hup ((c - F xstar) / 2) (by linarith)] with N hN
      linarith
    refine ⟨hlim, fun z hz => ?_⟩
    have hzX : z ∈ X := hX_closed.mem_of_mapClusterPt hz (Eventually.of_forall hmem)
    have hcont : ContinuousAt F z := (hF_cont z (hXU hzX)).continuousAt
      (hU_open.mem_nhds (hXU hzX))
    have hcl := hz.tendsto_comp hcont
    have hcl' : ClusterPt (F z) (𝓝 (F xstar)) := ClusterPt.mono hcl hlim
    have heq : F z = F xstar := eq_of_nhds_neBot hcl'
    exact ⟨hzX, fun y hy => heq ▸ hxstar.2 y hy⟩
