-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_koebe_lap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:16:36.06914+00:00
-- url     : https://prove2.me/submissions/a73f0f9a-2ffc-4640-947a-4728c1361178

import Theorems.hex_d5.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_core_facts

set_option autoImplicit false

open Real Set Filter Topology MeasureTheory
open scoped ENNReal

namespace MisiF
open NatInvMeasMWU

/-- The logistic factor `S(y) = 1/(e^{-ay}+1)`. -/
noncomputable def S (a y : ℝ) : ℝ := 1 / (Real.exp (-a * y) + 1)

theorem Fconj_eq' (a b y : ℝ) : Fconj a b y = y + b - S a y := rfl

theorem S_pos (a y : ℝ) : 0 < S a y := by unfold S; positivity

theorem S_lt_one (a y : ℝ) : S a y < 1 := by
  unfold S
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-a * y)]

theorem hasDerivAt_S (a y : ℝ) : HasDerivAt (S a) (a * S a y * (1 - S a y)) y := by
  have hE : HasDerivAt (fun y => Real.exp (-a * y) + 1) (Real.exp (-a * y) * (-a)) y := by
    have := ((hasDerivAt_id y).const_mul (-a)).exp
    simpa using this.add_const 1
  have hne : Real.exp (-a * y) + 1 ≠ 0 := by positivity
  have h := hE.inv hne
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
  · simp [S]
  · simp only [S]
    field_simp
    ring

/-- `F' = 1 - a u` with `u = S(1-S)`. -/
noncomputable def D1 (a y : ℝ) : ℝ := 1 - a * (S a y * (1 - S a y))
/-- `F'' = -a² u (1-2S)`. -/
noncomputable def D2 (a y : ℝ) : ℝ := -a ^ 2 * (S a y * (1 - S a y)) * (1 - 2 * S a y)
/-- `F''' = -a³ u (1-6u)`. -/
noncomputable def D3 (a y : ℝ) : ℝ :=
  -a ^ 3 * (S a y * (1 - S a y)) * (1 - 6 * (S a y * (1 - S a y)))

theorem hasDerivAt_F (a b y : ℝ) : HasDerivAt (Fconj a b) (D1 a y) y := by
  have h : HasDerivAt (fun z => z + b - S a z) (1 - a * S a y * (1 - S a y)) y :=
    ((hasDerivAt_id' y).add_const b).sub (hasDerivAt_S a y)
  exact h.congr_deriv (by simp only [D1]; ring)

theorem hasDerivAt_D1 (a y : ℝ) : HasDerivAt (D1 a) (D2 a y) y := by
  have hS := hasDerivAt_S a y
  have h : HasDerivAt (fun z => 1 - a * (S a z * (1 - S a z)))
      (0 - a * (a * S a y * (1 - S a y) * (1 - S a y) + S a y * (0 - a * S a y * (1 - S a y)))) y :=
    (hasDerivAt_const y (1 : ℝ)).sub ((hS.mul ((hasDerivAt_const y (1 : ℝ)).sub hS)).const_mul a)
  exact h.congr_deriv (by simp only [D2]; ring)

theorem hasDerivAt_D2 (a y : ℝ) : HasDerivAt (D2 a) (D3 a y) y := by
  have hS := hasDerivAt_S a y
  have h : HasDerivAt (fun z => -a ^ 2 * (S a z * (1 - S a z)) * (1 - 2 * S a z))
      (-a ^ 2 * (a * S a y * (1 - S a y) * (1 - S a y) + S a y * (0 - a * S a y * (1 - S a y)))
          * (1 - 2 * S a y) + -a ^ 2 * (S a y * (1 - S a y)) * (0 - 2 * (a * S a y * (1 - S a y)))) y :=
    ((hS.mul ((hasDerivAt_const y (1 : ℝ)).sub hS)).const_mul (-a ^ 2)).mul
      ((hasDerivAt_const y (1 : ℝ)).sub (hS.const_mul 2))
  exact h.congr_deriv (by simp only [D3]; ring)

/-! ### Derivatives of the iterates -/

noncomputable def d1 (a b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => D1 a ((Fconj a b)^[n] x) * d1 a b n x

noncomputable def d2 (a b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => D2 a ((Fconj a b)^[n] x) * d1 a b n x ^ 2 + D1 a ((Fconj a b)^[n] x) * d2 a b n x

noncomputable def d3 (a b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => D3 a ((Fconj a b)^[n] x) * d1 a b n x ^ 3
      + 3 * D2 a ((Fconj a b)^[n] x) * d1 a b n x * d2 a b n x
      + D1 a ((Fconj a b)^[n] x) * d3 a b n x

theorem hasDerivAt_iter (a b : ℝ) :
    ∀ (n : ℕ) (x : ℝ), HasDerivAt (Fconj a b)^[n] (d1 a b n x) x
  | 0, x => by simpa [d1] using hasDerivAt_id x
  | n + 1, x => by
    rw [Function.iterate_succ']
    exact (hasDerivAt_F a b _).comp x (hasDerivAt_iter a b n x)

theorem hasDerivAt_d1 (a b : ℝ) : ∀ (n : ℕ) (x : ℝ), HasDerivAt (d1 a b n) (d2 a b n x) x
  | 0, x => by
    have h : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
    exact h
  | n + 1, x => by
    have h : HasDerivAt (fun z => D1 a ((Fconj a b)^[n] z) * d1 a b n z)
        (D2 a ((Fconj a b)^[n] x) * d1 a b n x * d1 a b n x
          + D1 a ((Fconj a b)^[n] x) * d2 a b n x) x :=
      ((hasDerivAt_D1 a _).comp x (hasDerivAt_iter a b n x)).mul (hasDerivAt_d1 a b n x)
    exact h.congr_deriv (by simp only [d2]; ring)

theorem hasDerivAt_d2 (a b : ℝ) : ∀ (n : ℕ) (x : ℝ), HasDerivAt (d2 a b n) (d3 a b n x) x
  | 0, x => by
    have h : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    exact h
  | n + 1, x => by
    have h : HasDerivAt (fun z => D2 a ((Fconj a b)^[n] z) * d1 a b n z ^ 2
          + D1 a ((Fconj a b)^[n] z) * d2 a b n z)
        (D3 a ((Fconj a b)^[n] x) * d1 a b n x * d1 a b n x ^ 2
          + D2 a ((Fconj a b)^[n] x) * (↑2 * d1 a b n x ^ (2 - 1) * d2 a b n x)
          + (D2 a ((Fconj a b)^[n] x) * d1 a b n x * d2 a b n x
          + D1 a ((Fconj a b)^[n] x) * d3 a b n x)) x :=
      (((hasDerivAt_D2 a _).comp x (hasDerivAt_iter a b n x)).mul
        ((hasDerivAt_d1 a b n x).pow 2)).add
      (((hasDerivAt_D1 a _).comp x (hasDerivAt_iter a b n x)).mul (hasDerivAt_d2 a b n x))
    exact h.congr_deriv (by simp only [d3]; push_cast; ring)

/-! ### Schwarzian derivative -/

noncomputable def SchF (a y : ℝ) : ℝ := D3 a y / D1 a y - 3 / 2 * (D2 a y / D1 a y) ^ 2

noncomputable def SchN (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  d3 a b n x / d1 a b n x - 3 / 2 * (d2 a b n x / d1 a b n x) ^ 2

theorem SchN_succ (a b : ℝ) (n : ℕ) (x : ℝ) (h1 : d1 a b n x ≠ 0)
    (h2 : D1 a ((Fconj a b)^[n] x) ≠ 0) :
    SchN a b (n + 1) x = SchF a ((Fconj a b)^[n] x) * d1 a b n x ^ 2 + SchN a b n x := by
  simp only [SchN, SchF, d1, d2, d3]
  field_simp
  ring

theorem SchF_neg (a y : ℝ) (ha : 4 < a) (h : D1 a y ≠ 0) : SchF a y < 0 := by
  have hu0 : 0 < S a y * (1 - S a y) := mul_pos (S_pos a y) (by linarith [S_lt_one a y])
  have hu1 : S a y * (1 - S a y) ≤ 1 / 4 := by nlinarith [sq_nonneg (S a y - 1 / 2)]
  have key : SchF a y = -a ^ 3 * (S a y * (1 - S a y)) *
      (1 + (S a y * (1 - S a y)) * (a / 2 - 6)) / D1 a y ^ 2 := by
    simp only [SchF, D2, D3]
    field_simp
    have h2S : (1 - 2 * S a y) ^ 2 = 1 - 4 * (S a y * (1 - S a y)) := by ring
    simp only [D1] at h ⊢
    ring_nf
  rw [key]
  have hD : 0 < D1 a y ^ 2 := by positivity
  have hbr : 0 < 1 + (S a y * (1 - S a y)) * (a / 2 - 6) := by
    rcases le_or_gt (a / 2 - 6) 0 with h6 | h6
    · nlinarith
    · nlinarith
  apply div_neg_of_neg_of_pos _ hD
  have : 0 < a ^ 3 := by positivity
  nlinarith [mul_pos (mul_pos this hu0) hbr]

theorem d1_succ_ne (a b : ℝ) (n : ℕ) (x : ℝ) (h : d1 a b (n + 1) x ≠ 0) :
    d1 a b n x ≠ 0 ∧ D1 a ((Fconj a b)^[n] x) ≠ 0 := by
  simp only [d1] at h
  exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩

theorem SchN_nonpos (a b : ℝ) (ha : 4 < a) :
    ∀ (n : ℕ) (x : ℝ), d1 a b n x ≠ 0 → SchN a b n x ≤ 0
  | 0, x, _ => by simp [SchN, d1, d2, d3]
  | n + 1, x, h => by
    obtain ⟨h1, h2⟩ := d1_succ_ne a b n x h
    rw [SchN_succ a b n x h1 h2]
    have := SchF_neg a _ ha h2
    have := SchN_nonpos a b ha n x h1
    nlinarith [sq_nonneg (d1 a b n x)]

theorem SchN_neg (a b : ℝ) (ha : 4 < a) (n : ℕ) (x : ℝ) (h : d1 a b (n + 1) x ≠ 0) :
    SchN a b (n + 1) x < 0 := by
  obtain ⟨h1, h2⟩ := d1_succ_ne a b n x h
  rw [SchN_succ a b n x h1 h2]
  have := SchF_neg a _ ha h2
  have := SchN_nonpos a b ha n x h1
  have : 0 < d1 a b n x ^ 2 := by positivity
  nlinarith

end MisiF

namespace MisiConvex

/-- Comparison of increments: if `f' ≤ h'` on `[u,v]` then `f v - f u ≤ h v - h u`. -/
theorem incr_le_of_deriv_le {f f' h h' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ∀ t ∈ Icc u v, HasDerivAt f (f' t) t) (hh : ∀ t ∈ Icc u v, HasDerivAt h (h' t) t)
    (hle : ∀ t ∈ Icc u v, f' t ≤ h' t) : f v - f u ≤ h v - h u := by
  have hmono : MonotoneOn (fun t => h t - f t) (Icc u v) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) (f' := fun t => h' t - f' t)
    · intro t ht
      exact ((hh t ht).sub (hf t ht)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Icc u v := interior_subset ht
      exact ((hh t ht').sub (hf t ht')).hasDerivWithinAt
    · intro t ht
      have := hle t (interior_subset ht); linarith
  have := hmono ⟨le_refl u, huv⟩ ⟨huv, le_refl v⟩ huv
  simp only at this
  linarith

/-- One side of a point where a convex function is at least its value there. -/
theorem convex_one_side {ψ : ℝ → ℝ} {a b x : ℝ} (hconv : ConvexOn ℝ (Icc a b) ψ)
    (hx : x ∈ Icc a b) :
    (∀ t ∈ Icc x b, ψ x ≤ ψ t) ∨ (∀ t ∈ Icc a x, ψ x ≤ ψ t) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t2, ht2, h2⟩, ⟨t1, ht1, h1⟩⟩ := hcon
  have hseg : x ∈ segment ℝ t1 t2 := by
    rw [segment_eq_Icc (ht1.2.trans ht2.1)]
    exact ⟨ht1.2, ht2.1⟩
  have := hconv.le_on_segment ⟨ht1.1, ht1.2.trans hx.2⟩ ⟨hx.1.trans ht2.1, ht2.2⟩ hseg
  rcases le_total (ψ t1) (ψ t2) with h | h
  · rw [max_eq_right h] at this; linarith
  · rw [max_eq_left h] at this; linarith

/-- **Density bound** (Misiurewicz 1981, Prop. (3.2)): if `g' > 0` and `1/√g'` is convex
on `[a,b]`, then at every `x ∈ [a,b]` the distance from `g x` to `{g a, g b}` is at most
`g'(x) (b - a)`. -/
theorem density_bound (g gd : ℝ → ℝ) (a b : ℝ)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (gd t) t) (hpos : ∀ t ∈ Icc a b, 0 < gd t)
    (hconv : ConvexOn ℝ (Icc a b) (fun t => 1 / √(gd t))) (x : ℝ) (hx : x ∈ Icc a b) :
    min (g x - g a) (g b - g x) ≤ gd x * (b - a) := by
  have key : ∀ t ∈ Icc a b, 1 / √(gd x) ≤ 1 / √(gd t) → gd t ≤ gd x := by
    intro t ht h
    have h1 : 0 < √(gd t) := Real.sqrt_pos.2 (hpos t ht)
    have h2 : 0 < √(gd x) := Real.sqrt_pos.2 (hpos x hx)
    rw [one_div_le_one_div h2 h1] at h
    have := Real.sqrt_le_sqrt_iff (hpos x hx).le |>.1 h
    exact this
  rcases convex_one_side hconv hx with hR | hL
  · have : g b - g x ≤ gd x * b - gd x * x := by
      apply incr_le_of_deriv_le hx.2 (fun t ht => hg t ⟨hx.1.trans ht.1, ht.2⟩)
        (fun t _ => (hasDerivAt_id t).const_mul (gd x))
      intro t ht
      simpa using key t ⟨hx.1.trans ht.1, ht.2⟩ (hR t ht)
    have hgx := (hpos x hx).le
    calc min (g x - g a) (g b - g x) ≤ g b - g x := min_le_right _ _
      _ ≤ gd x * (b - x) := by linarith
      _ ≤ gd x * (b - a) := by nlinarith [hx.1]
  · have : g x - g a ≤ gd x * x - gd x * a := by
      apply incr_le_of_deriv_le hx.1 (fun t ht => hg t ⟨ht.1, ht.2.trans hx.2⟩)
        (fun t _ => (hasDerivAt_id t).const_mul (gd x))
      intro t ht
      simpa using key t ⟨ht.1, ht.2.trans hx.2⟩ (hL t ht)
    have hgx := (hpos x hx).le
    calc min (g x - g a) (g b - g x) ≤ g x - g a := min_le_left _ _
      _ ≤ gd x * (x - a) := by linarith
      _ ≤ gd x * (b - a) := by nlinarith [hx.2]

theorem chord_le {ψ : ℝ → ℝ} {s : Set ℝ} (hconv : ConvexOn ℝ s ψ) {u v t : ℝ} (hu : u ∈ s)
    (hv : v ∈ s) (huv : u < v) (ht : t ∈ Icc u v) :
    ψ t ≤ ψ u + (ψ v - ψ u) / (v - u) * (t - u) := by
  have h3 : 0 < v - u := by linarith
  have e : (ψ v - ψ u) / (v - u) * (t - u) = ((ψ v - ψ u) * (t - u)) / (v - u) := by ring
  rw [e]
  suffices (ψ t - ψ u) * (v - u) ≤ (ψ v - ψ u) * (t - u) by
    have : ψ t - ψ u ≤ ((ψ v - ψ u) * (t - u)) / (v - u) := by rw [le_div_iff₀ h3]; linarith
    linarith
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · subst h'; linarith
  have := hconv.slope_mono_adjacent hu hv h h'
  have h1 : 0 < t - u := by linarith
  have h2 : 0 < v - t := by linarith
  rw [div_le_div_iff₀ h1 h2] at this
  linear_combination this

theorem below_left {ψ : ℝ → ℝ} {s : Set ℝ} (hconv : ConvexOn ℝ s ψ) {u v t : ℝ} (hu : u ∈ s)
    (hv : v ∈ s) (ht : t ∈ s) (huv : u < v) (htu : t ≤ u) :
    ψ u - (ψ v - ψ u) / (v - u) * (u - t) ≤ ψ t := by
  have h3 : 0 < v - u := by linarith
  have e : (ψ v - ψ u) / (v - u) * (u - t) = ((ψ v - ψ u) * (u - t)) / (v - u) := by ring
  rw [e]
  suffices (ψ u - ψ t) * (v - u) ≤ (ψ v - ψ u) * (u - t) by
    have : ψ u - ψ t ≤ ((ψ v - ψ u) * (u - t)) / (v - u) := by rw [le_div_iff₀ h3]; linarith
    linarith
  rcases eq_or_lt_of_le htu with h | h
  · subst h; simp
  have := hconv.slope_mono_adjacent ht hv h huv
  have h1 : 0 < u - t := by linarith
  rw [div_le_div_iff₀ h1 h3] at this
  linarith

theorem above_right {ψ : ℝ → ℝ} {s : Set ℝ} (hconv : ConvexOn ℝ s ψ) {u v t : ℝ} (hu : u ∈ s)
    (hv : v ∈ s) (ht : t ∈ s) (huv : u < v) (hvt : v ≤ t) :
    ψ v + (ψ v - ψ u) / (v - u) * (t - v) ≤ ψ t := by
  have h3 : 0 < v - u := by linarith
  have e : (ψ v - ψ u) / (v - u) * (t - v) = ((ψ v - ψ u) * (t - v)) / (v - u) := by ring
  rw [e]
  suffices (ψ v - ψ u) * (t - v) ≤ (ψ t - ψ v) * (v - u) by
    have : ((ψ v - ψ u) * (t - v)) / (v - u) ≤ ψ t - ψ v := by rw [div_le_iff₀ h3]; linarith
    linarith
  rcases eq_or_lt_of_le hvt with h | h
  · subst h; simp
  have := hconv.slope_mono_adjacent hu ht huv h
  have h1 : 0 < t - v := by linarith
  rw [div_le_div_iff₀ h3 h1] at this
  linarith

theorem psi_sq {gd : ℝ → ℝ} {t : ℝ} (h : 0 < gd t) : gd t = 1 / (1 / √(gd t)) ^ 2 := by
  rw [div_pow, one_pow, one_div_one_div, Real.sq_sqrt h.le]

theorem nonneg_incr {g gd : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : ∀ t ∈ Icc u v, HasDerivAt g (gd t) t) (hpos : ∀ t ∈ Icc u v, 0 < gd t) :
    0 ≤ g v - g u := by
  have := incr_le_of_deriv_le (f := fun _ => (0 : ℝ)) (f' := fun _ => 0) huv
    (fun t _ => hasDerivAt_const t 0) hg (fun t ht => (hpos t ht).le)
  simpa using this

/-- Core of the Koebe principle: with `ψ = 1/√g'` convex and `g' > 0` on `[a,d]`, if `g(J)`,
`J = [b,c]`, has `τ`-space on both sides inside `g([a,d])`, then `ψ y ≤ (1 + 1/τ) ψ x` on `J`. -/
theorem koebe_psi (g gd : ℝ → ℝ) (a b c d τ : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hτ : 0 < τ) (hg : ∀ t ∈ Icc a d, HasDerivAt g (gd t) t) (hpos : ∀ t ∈ Icc a d, 0 < gd t)
    (hconv : ConvexOn ℝ (Icc a d) (fun t => 1 / √(gd t)))
    (hL : τ * (g c - g b) ≤ g b - g a) (hR : τ * (g c - g b) ≤ g d - g c)
    (x y : ℝ) (hx : x ∈ Icc b c) (hy : y ∈ Icc b c) :
    1 / √(gd y) ≤ (1 + 1 / τ) * (1 / √(gd x)) := by
  set ψ : ℝ → ℝ := fun t => 1 / √(gd t) with hψ
  have hψpos : ∀ t ∈ Icc a d, 0 < ψ t := fun t ht => by
    simp only [hψ]; exact one_div_pos.2 (Real.sqrt_pos.2 (hpos t ht))
  have hxI : x ∈ Icc a d := ⟨hab.trans hx.1, hx.2.trans hcd⟩
  have hyI : y ∈ Icc a d := ⟨hab.trans hy.1, hy.2.trans hcd⟩
  have hgdψ : ∀ t ∈ Icc a d, gd t = 1 / ψ t ^ 2 := fun t ht => psi_sq (hpos t ht)
  have hψx := hψpos x hxI
  have hψy := hψpos y hyI
  show ψ y ≤ (1 + 1 / τ) * ψ x
  by_cases hle : ψ y ≤ ψ x
  · have : 0 ≤ 1 / τ * ψ x := by positivity
    nlinarith
  push Not at hle
  have hxy : x ≠ y := by rintro rfl; exact lt_irrefl _ hle
  -- the final algebra
  have finish : ∀ m : ℝ, 0 < m → τ * (1 / (m * ψ x) - 1 / (m * ψ y)) ≤ 1 / (m * ψ y) →
      ψ y ≤ (1 + 1 / τ) * ψ x := by
    intro m hm h
    have e1 : 1 / (m * ψ x) - 1 / (m * ψ y) = (ψ y - ψ x) / (m * ψ x * ψ y) := by
      field_simp
    rw [e1] at h
    have e2 : 1 / (m * ψ y) = ψ x / (m * ψ x * ψ y) := by field_simp
    rw [e2, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)] at h
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul, ← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith
  rcases lt_or_gt_of_ne hxy with hxy' | hxy'
  · -- x < y : use the right side
    set m := (ψ y - ψ x) / (y - x) with hm
    have hm0 : 0 < m := div_pos (by linarith) (by linarith)
    apply finish m hm0
    -- upper bound for g d - g c
    have hA : ∀ t ∈ Icc c d, 0 < ψ y + m * (t - y) ∧ ψ y + m * (t - y) ≤ ψ t := by
      intro t ht
      have hyt : y ≤ t := hy.2.trans ht.1
      refine ⟨by nlinarith, ?_⟩
      have := above_right hconv hxI hyI ⟨hab.trans (hbc.trans ht.1), ht.2⟩ hxy' hyt
      simpa [hψ, hm] using this
    have hR' : g d - g c ≤ (-1 / (m * (ψ y + m * (d - y)))) - (-1 / (m * (ψ y + m * (c - y)))) := by
      apply incr_le_of_deriv_le hcd (fun t ht => hg t ⟨hab.trans (hbc.trans ht.1), ht.2⟩)
        (h' := fun t => 1 / (ψ y + m * (t - y)) ^ 2)
      · intro t ht
        have hA0 := (hA t ht).1
        have h1 : HasDerivAt (fun t => m * (ψ y + m * (t - y))) (m * m) t := by
          have := ((hasDerivAt_id t).sub_const y).const_mul m |>.const_add (ψ y) |>.const_mul m
          simpa using this
        have h2 := (h1.inv (by positivity)).neg
        refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
        · simp [div_eq_mul_inv]
        · field_simp
      · intro t ht
        have htI : t ∈ Icc a d := ⟨hab.trans (hbc.trans ht.1), ht.2⟩
        rw [hgdψ t htI]
        have hA0 := (hA t ht).1
        have := (hA t ht).2
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hA0.le this 2
    have hc_y : 0 < ψ y + m * (c - y) := (hA c ⟨le_refl c, hcd⟩).1
    have hd_y : 0 < ψ y + m * (d - y) := (hA d ⟨hcd, le_refl d⟩).1
    have hcy : ψ y ≤ ψ y + m * (c - y) := by nlinarith [hy.2]
    have bound1 : g d - g c ≤ 1 / (m * ψ y) := by
      have h1 : -1 / (m * (ψ y + m * (d - y))) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg (by norm_num); positivity
      have h2 : 1 / (m * (ψ y + m * (c - y))) ≤ 1 / (m * ψ y) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left hcy hm0.le
      have h3 : -(-1 / (m * (ψ y + m * (c - y)))) = 1 / (m * (ψ y + m * (c - y))) := by ring
      linarith
    -- lower bound for g c - g b
    have hB : ∀ t ∈ Icc x y, 0 < ψ x + m * (t - x) ∧ ψ t ≤ ψ x + m * (t - x) := by
      intro t ht
      refine ⟨by nlinarith [ht.1], ?_⟩
      have := chord_le hconv hxI hyI hxy' ht
      simpa [hψ, hm] using this
    have hlow : (-1 / (m * (ψ x + m * (y - x)))) - (-1 / (m * (ψ x + m * (x - x))))
        ≤ g y - g x := by
      apply incr_le_of_deriv_le hxy'.le (f' := fun t => 1 / (ψ x + m * (t - x)) ^ 2)
      · intro t ht
        have hB0 := (hB t ht).1
        have h1 : HasDerivAt (fun t => m * (ψ x + m * (t - x))) (m * m) t := by
          have := ((hasDerivAt_id t).sub_const x).const_mul m |>.const_add (ψ x) |>.const_mul m
          simpa using this
        have h2 := (h1.inv (by positivity)).neg
        refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
        · simp [div_eq_mul_inv]
        · field_simp
      · intro t ht
        exact hg t ⟨hab.trans (hx.1.trans ht.1), ht.2.trans (hy.2.trans hcd)⟩
      · intro t ht
        have htI : t ∈ Icc a d :=
          ⟨hab.trans (hx.1.trans ht.1), ht.2.trans (hy.2.trans hcd)⟩
        rw [hgdψ t htI]
        have := (hB t ht).2
        apply one_div_le_one_div_of_le (pow_pos (hψpos t htI) 2)
        exact pow_le_pow_left₀ (hψpos t htI).le this 2
    have hyx : ψ x + m * (y - x) = ψ y := by
      simp only [hm]; field_simp; ring
    rw [hyx, sub_self, mul_zero, add_zero] at hlow
    have hgxb := nonneg_incr hx.1 (fun t ht => hg t ⟨hab.trans ht.1, ht.2.trans (hx.2.trans hcd)⟩)
      (fun t ht => hpos t ⟨hab.trans ht.1, ht.2.trans (hx.2.trans hcd)⟩)
    have hgcy := nonneg_incr hy.2 (fun t ht => hg t ⟨hab.trans (hy.1.trans ht.1), ht.2.trans hcd⟩)
      (fun t ht => hpos t ⟨hab.trans (hy.1.trans ht.1), ht.2.trans hcd⟩)
    have e3 : (-1 / (m * ψ y)) - (-1 / (m * ψ x)) = 1 / (m * ψ x) - 1 / (m * ψ y) := by ring
    rw [e3] at hlow
    have : τ * (1 / (m * ψ x) - 1 / (m * ψ y)) ≤ τ * (g c - g b) :=
      mul_le_mul_of_nonneg_left (by linarith) hτ.le
    linarith
  · -- y < x : use the left side
    set m := (ψ y - ψ x) / (x - y) with hm
    have hm0 : 0 < m := div_pos (by linarith) (by linarith)
    apply finish m hm0
    have hA : ∀ t ∈ Icc a b, 0 < ψ y + m * (y - t) ∧ ψ y + m * (y - t) ≤ ψ t := by
      intro t ht
      have hty : t ≤ y := ht.2.trans hy.1
      refine ⟨by nlinarith, ?_⟩
      have := below_left hconv hyI hxI ⟨ht.1, ht.2.trans (hbc.trans hcd)⟩ hxy' hty
      have e : ψ y - (ψ x - ψ y) / (x - y) * (y - t) = ψ y + m * (y - t) := by
        simp only [hm]; ring
      rw [← e]; simpa [hψ] using this
    have hL' : g b - g a ≤ (1 / (m * (ψ y + m * (y - b)))) - (1 / (m * (ψ y + m * (y - a)))) := by
      apply incr_le_of_deriv_le hab (fun t ht => hg t ⟨ht.1, ht.2.trans (hbc.trans hcd)⟩)
        (h' := fun t => 1 / (ψ y + m * (y - t)) ^ 2)
      · intro t ht
        have hA0 := (hA t ht).1
        have h1 : HasDerivAt (fun t => m * (ψ y + m * (y - t))) (m * (m * (0 - 1))) t := by
          have := (((hasDerivAt_const t y).sub (hasDerivAt_id t)).const_mul m).const_add (ψ y)
            |>.const_mul m
          simpa using this
        have h2 := h1.inv (by positivity)
        refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
        · simp [div_eq_mul_inv]
        · field_simp; ring
      · intro t ht
        rw [hgdψ t ⟨ht.1, ht.2.trans (hbc.trans hcd)⟩]
        have hA0 := (hA t ht).1
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hA0.le (hA t ht).2 2
    have ha_y : 0 < ψ y + m * (y - a) := (hA a ⟨le_refl a, hab⟩).1
    have hb_y : 0 < ψ y + m * (y - b) := (hA b ⟨hab, le_refl b⟩).1
    have hby : ψ y ≤ ψ y + m * (y - b) := by nlinarith [hy.1]
    have bound1 : g b - g a ≤ 1 / (m * ψ y) := by
      have h1 : 0 ≤ 1 / (m * (ψ y + m * (y - a))) := by positivity
      have h2 : 1 / (m * (ψ y + m * (y - b))) ≤ 1 / (m * ψ y) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left hby hm0.le
      linarith
    have hB : ∀ t ∈ Icc y x, 0 < ψ y - m * (t - y) ∧ ψ t ≤ ψ y - m * (t - y) := by
      intro t ht
      have hxx : ψ y - m * (x - y) = ψ x := by simp only [hm]; field_simp; ring
      refine ⟨by nlinarith [ht.2], ?_⟩
      have := chord_le hconv hyI hxI hxy' ht
      have e : ψ y + (ψ x - ψ y) / (x - y) * (t - y) = ψ y - m * (t - y) := by
        simp only [hm]; ring
      rw [← e]; simpa [hψ] using this
    have hlow : (1 / (m * (ψ y - m * (x - y)))) - (1 / (m * (ψ y - m * (y - y))))
        ≤ g x - g y := by
      apply incr_le_of_deriv_le hxy'.le (f' := fun t => 1 / (ψ y - m * (t - y)) ^ 2)
      · intro t ht
        have hB0 := (hB t ht).1
        have h1 : HasDerivAt (fun t => m * (ψ y - m * (t - y))) (m * (0 - m * 1)) t := by
          have := (((hasDerivAt_id t).sub_const y).const_mul m).const_sub (ψ y) |>.const_mul m
          simpa using this
        have h2 := h1.inv (by positivity)
        refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
        · simp [div_eq_mul_inv]
        · field_simp; ring
      · intro t ht
        exact hg t ⟨hab.trans (hy.1.trans ht.1), ht.2.trans (hx.2.trans hcd)⟩
      · intro t ht
        have htI : t ∈ Icc a d :=
          ⟨hab.trans (hy.1.trans ht.1), ht.2.trans (hx.2.trans hcd)⟩
        rw [hgdψ t htI]
        apply one_div_le_one_div_of_le (pow_pos (hψpos t htI) 2)
        exact pow_le_pow_left₀ (hψpos t htI).le (hB t ht).2 2
    have hxx : ψ y - m * (x - y) = ψ x := by simp only [hm]; field_simp; ring
    rw [hxx, sub_self, mul_zero, sub_zero] at hlow
    have hgyb := nonneg_incr hy.1 (fun t ht => hg t ⟨hab.trans ht.1, ht.2.trans (hy.2.trans hcd)⟩)
      (fun t ht => hpos t ⟨hab.trans ht.1, ht.2.trans (hy.2.trans hcd)⟩)
    have hgcx := nonneg_incr hx.2 (fun t ht => hg t ⟨hab.trans (hx.1.trans ht.1), ht.2.trans hcd⟩)
      (fun t ht => hpos t ⟨hab.trans (hx.1.trans ht.1), ht.2.trans hcd⟩)
    have : τ * (1 / (m * ψ x) - 1 / (m * ψ y)) ≤ τ * (g c - g b) :=
      mul_le_mul_of_nonneg_left (by linarith) hτ.le
    linarith

/-- **Koebe principle** (de Melo–van Strien, One-Dimensional Dynamics, Thm IV.1.2; via the
convexity of `1/√g'`, Misiurewicz 1981 (3.1)). -/
theorem koebe (g gd : ℝ → ℝ) (a b c d τ : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hτ : 0 < τ) (hg : ∀ t ∈ Icc a d, HasDerivAt g (gd t) t) (hpos : ∀ t ∈ Icc a d, 0 < gd t)
    (hconv : ConvexOn ℝ (Icc a d) (fun t => 1 / √(gd t)))
    (hL : τ * (g c - g b) ≤ g b - g a) (hR : τ * (g c - g b) ≤ g d - g c)
    (x y : ℝ) (hx : x ∈ Icc b c) (hy : y ∈ Icc b c) :
    gd x ≤ ((1 + τ) / τ) ^ 2 * gd y := by
  have h := koebe_psi g gd a b c d τ hab hbc hcd hτ hg hpos hconv hL hR x y hx hy
  have hxI : x ∈ Icc a d := ⟨hab.trans hx.1, hx.2.trans hcd⟩
  have hyI : y ∈ Icc a d := ⟨hab.trans hy.1, hy.2.trans hcd⟩
  rw [psi_sq (hpos x hxI), psi_sq (hpos y hyI)]
  have hψx : 0 < 1 / √(gd x) := one_div_pos.2 (Real.sqrt_pos.2 (hpos x hxI))
  have hψy : 0 < 1 / √(gd y) := one_div_pos.2 (Real.sqrt_pos.2 (hpos y hyI))
  have e : (1 + τ) / τ = 1 + 1 / τ := by field_simp; ring
  rw [e]
  have hK : 0 < 1 + 1 / τ := by positivity
  rw [div_le_iff₀ (by positivity), mul_comm, ← mul_assoc, mul_one_div, le_div_iff₀ (by positivity)]
  rw [one_mul]
  have := pow_le_pow_left₀ hψy.le h 2
  calc (1 / √(gd y)) ^ 2 ≤ ((1 + 1 / τ) * (1 / √(gd x))) ^ 2 := this
    _ = (1 / √(gd x)) ^ 2 * (1 + 1 / τ) ^ 2 := by ring

/-- If `e > 0` with `2 e e'' ≤ 3 e'^2` (i.e. nonpositive Schwarzian of an antiderivative of
`e`), then `1/√e` is convex (Misiurewicz 1981, (3.1)). -/
theorem psi_convex (e e1 e2 : ℝ → ℝ) (u v : ℝ)
    (he : ∀ x ∈ Icc u v, HasDerivAt e (e1 x) x) (he1 : ∀ x ∈ Icc u v, HasDerivAt e1 (e2 x) x)
    (hpos : ∀ x ∈ Icc u v, 0 < e x) (hS : ∀ x ∈ Icc u v, 2 * e x * e2 x ≤ 3 * e1 x ^ 2) :
    ConvexOn ℝ (Icc u v) (fun x => 1 / √(e x)) := by
  have hd1 : ∀ x ∈ Icc u v, HasDerivAt (fun x => 1 / √(e x))
      (-e1 x / (2 * e x * √(e x))) x := by
    intro x hx
    have hsq := (he x hx).sqrt (hpos x hx).ne'
    have hs0 : √(e x) ≠ 0 := (Real.sqrt_pos.2 (hpos x hx)).ne'
    have h := hsq.inv hs0
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
    · simp
    · have hsq2 : √(e x) ^ 2 = e x := Real.sq_sqrt (hpos x hx).le
      try simp only [Pi.inv_apply]
      generalize hs : √(e x) = s at *
      rw [← hsq2]
      field_simp
  have hd2 : ∀ x ∈ Icc u v, HasDerivAt (fun x => -e1 x / (2 * e x * √(e x)))
      ((3 * e1 x ^ 2 - 2 * e x * e2 x) / (4 * e x ^ 2 * √(e x))) x := by
    intro x hx
    have hex := hpos x hx
    have hs0 : 0 < √(e x) := Real.sqrt_pos.2 hex
    have hsq := (he x hx).sqrt hex.ne'
    have hden := ((he x hx).const_mul 2).mul hsq
    have hden0 : 2 * e x * √(e x) ≠ 0 := by positivity
    have h := ((he1 x hx).neg).div hden hden0
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
    · simp
    · have hsq2 : √(e x) ^ 2 = e x := Real.sq_sqrt hex.le
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply]
      generalize hs : √(e x) = s at *
      rw [← hsq2]
      have hs0' : s ≠ 0 := hs0.ne'
      field_simp
      ring
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc u v)
    (f' := fun x => -e1 x / (2 * e x * √(e x)))
    (f'' := fun x => (3 * e1 x ^ 2 - 2 * e x * e2 x) / (4 * e x ^ 2 * √(e x)))
  · intro x hx; exact (hd1 x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (hd1 x (interior_subset hx)).hasDerivWithinAt
  · intro x hx; exact (hd2 x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have := hS x hx'
    have hex := hpos x hx'
    apply div_nonneg (by linarith)
    positivity

end MisiConvex

namespace MisiF
open NatInvMeasMWU

noncomputable def dd (a : ℝ) : ℝ := Real.sqrt (1 / 4 - 1 / a)

theorem S_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (S a) := by
  intro y y' h
  unfold S
  apply one_div_lt_one_div_of_lt (by positivity)
  have : Real.exp (-a * y') < Real.exp (-a * y) := Real.exp_lt_exp.2 (by nlinarith)
  linarith

theorem Fconj_eq (a b y : ℝ) : Fconj a b y = y + b - S a y := rfl

theorem dd_bounds (a : ℝ) (ha : 4 < a) : 0 < dd a ∧ dd a < 1 / 2 := by
  have h1 : 1 / a < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 < 1 / a := by positivity
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  rw [dd, Real.sqrt_lt' (by norm_num)]
  nlinarith

theorem dd_sq (a : ℝ) (ha : 4 < a) : dd a ^ 2 = 1 / 4 - 1 / a := by
  have h1 : 1 / a < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [dd, Real.sq_sqrt (by linarith)]

theorem dd_lower (a : ℝ) (ha : 55 / 2 ≤ a) : (4622 : ℝ) / 10000 ≤ dd a := by
  rw [dd]
  apply Real.le_sqrt_of_sq_le
  have : 1 / a ≤ 2 / 55 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  nlinarith

theorem yr_eq (a : ℝ) : yr a = (1 / a) * Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) := by
  simp only [yr, toY, critR, dd]
  congr 2
  ring

theorem yl_eq (a : ℝ) (ha : 4 < a) : yl a = - yr a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  rw [yr_eq]
  simp only [yl, toY, critL]
  rw [show (1 : ℝ) - (1 / 2 - Real.sqrt (1 / 4 - 1 / a)) = 1 / 2 + dd a by simp [dd]; ring]
  rw [show (1 / 2 - Real.sqrt (1 / 4 - 1 / a)) = 1 / 2 - dd a by simp [dd]]
  rw [show (1 / 2 - dd a) / (1 / 2 + dd a) = ((1 / 2 + dd a) / (1 / 2 - dd a))⁻¹ from
    (inv_div _ _).symm, Real.log_inv]
  ring

theorem S_yr (a : ℝ) (ha : 4 < a) : S a (yr a) = 1 / 2 + dd a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have ha0 : a ≠ 0 := by linarith
  have hR : 0 < (1 / 2 + dd a) / (1 / 2 - dd a) := div_pos (by linarith) (by linarith)
  have : -a * yr a = - Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) := by
    rw [yr_eq]; field_simp
  rw [S, this, Real.exp_neg, Real.exp_log hR]
  have hne : (1 / 2 - dd a) ≠ 0 := by linarith
  field_simp
  ring

theorem S_yl (a : ℝ) (ha : 4 < a) : S a (yl a) = 1 / 2 - dd a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have ha0 : a ≠ 0 := by linarith
  have hR : 0 < (1 / 2 + dd a) / (1 / 2 - dd a) := div_pos (by linarith) (by linarith)
  have : -a * yl a = Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) := by
    rw [yl_eq a ha, yr_eq]; field_simp
  rw [S, this, Real.exp_log hR]
  have hne : (1 / 2 - dd a) ≠ 0 := by linarith
  rw [div_add_one hne, one_div_div]
  have : (1 / 2 + dd a + (1 / 2 - dd a)) = 1 := by ring
  rw [this, div_one]

theorem S_yf (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) : S a (yf a b) = b := by
  have hr : 0 < b / (1 - b) := div_pos hb0 (by linarith)
  have : -a * yf a b = - Real.log (b / (1 - b)) := by
    simp only [yf, toY]; field_simp
  rw [S, this, Real.exp_neg, Real.exp_log hr]
  have : (1 - b) ≠ 0 := by linarith
  field_simp
  ring

/-- `S(1-S) < 1/a` outside `[y_l, y_r]`, `> 1/a` inside. -/
theorem D1_pos_left (a y : ℝ) (ha : 4 < a) (hy : y < yl a) :
    0 < 1 - a * (S a y * (1 - S a y)) := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hS : S a y < 1 / 2 - dd a := by
    rw [← S_yl a ha]; exact S_strictMono (by linarith) hy
  have hS0 := S_pos a y
  have : S a y * (1 - S a y) < 1 / a := by nlinarith
  have ha0 : 0 < a := by linarith
  have := mul_lt_mul_of_pos_left this ha0
  rw [mul_one_div_cancel ha0.ne'] at this
  linarith

theorem D1_pos_right (a y : ℝ) (ha : 4 < a) (hy : yr a < y) :
    0 < 1 - a * (S a y * (1 - S a y)) := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hS : 1 / 2 + dd a < S a y := by
    rw [← S_yr a ha]; exact S_strictMono (by linarith) hy
  have hS1 := S_lt_one a y
  have : S a y * (1 - S a y) < 1 / a := by nlinarith
  have ha0 : 0 < a := by linarith
  have := mul_lt_mul_of_pos_left this ha0
  rw [mul_one_div_cancel ha0.ne'] at this
  linarith

theorem D1_neg_mid (a y : ℝ) (ha : 4 < a) (hy1 : yl a < y) (hy2 : y < yr a) :
    1 - a * (S a y * (1 - S a y)) < 0 := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hS1 : 1 / 2 - dd a < S a y := by
    rw [← S_yl a ha]; exact S_strictMono (by linarith) hy1
  have hS2 : S a y < 1 / 2 + dd a := by
    rw [← S_yr a ha]; exact S_strictMono (by linarith) hy2
  have : 1 / a < S a y * (1 - S a y) := by nlinarith
  have ha0 : 0 < a := by linarith
  have := mul_lt_mul_of_pos_left this ha0
  rw [mul_one_div_cancel ha0.ne'] at this
  linarith


end MisiF

namespace DensAux
open NatInvMeasMWU MisiF

/-- Membership in the postcritical set `P = {p₀, y_l, p₅, p₁, y_f}`. -/
def inP (a b y : ℝ) : Prop :=
  y = Fconj a b (yr a) ∨ y = yl a ∨ y = Fconj a b (yl a) ∨ y = Fconj a b (Fconj a b (yl a)) ∨
    y = yf a b

theorem inP_F (a b : ℝ) (h₂ : Fconj a b (Fconj a b (yr a)) = yl a)
    (h₃ : Fconj a b (Fconj a b (Fconj a b (yl a))) = yf a b)
    (hFf : Fconj a b (yf a b) = yf a b) (y : ℝ) (hy : inP a b y) : inP a b (Fconj a b y) := by
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl h₂)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h₃)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hFf)))

theorem inP_iter (a b : ℝ) (h₂ : Fconj a b (Fconj a b (yr a)) = yl a)
    (h₃ : Fconj a b (Fconj a b (Fconj a b (yl a))) = yf a b)
    (hFf : Fconj a b (yf a b) = yf a b) (k : ℕ) (y : ℝ) (hy : inP a b y) :
    inP a b ((Fconj a b)^[k] y) := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact inP_F a b h₂ h₃ hFf _ ih

theorem D1_ne (a y : ℝ) (ha : 4 < a) (h1 : y ≠ yl a) (h2 : y ≠ yr a) : D1 a y ≠ 0 := by
  rcases lt_or_gt_of_ne h1 with h | h
  · exact (D1_pos_left a y ha h).ne'
  rcases lt_or_gt_of_ne h2 with h' | h'
  · exact (D1_neg_mid a y ha h h').ne
  · exact (D1_pos_right a y ha h').ne'

section
variable (a b : ℝ)

/-- The laps' endpoints: preimages of the critical points up to time `n-1`, and `∂K`. -/
def Z (n : ℕ) : Set ℝ :=
  {x | x ∈ Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∧
      ∃ k < n, (Fconj a b)^[k] x = yl a ∨ (Fconj a b)^[k] x = yr a} ∪
    {Fconj a b (yr a), Fconj a b (yl a)}

end

theorem Z_mono (a b : ℝ) (n : ℕ) : Z a b n ⊆ Z a b (n + 1) := by
  rintro x (⟨hx, k, hk, h⟩ | h)
  · exact Or.inl ⟨hx, k, by omega, h⟩
  · exact Or.inr h

theorem Z_endpoint (a b : ℝ) (h₂ : Fconj a b (Fconj a b (yr a)) = yl a)
    (h₃ : Fconj a b (Fconj a b (Fconj a b (yl a))) = yf a b)
    (hFf : Fconj a b (yf a b) = yf a b) (n : ℕ) (z : ℝ) (hz : z ∈ Z a b n) :
    inP a b ((Fconj a b)^[n] z) := by
  rcases hz with ⟨_, k, hk, h⟩ | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + k := ⟨n - k - 1, by omega⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply]
    apply inP_iter a b h₂ h₃ hFf
    rcases h with h | h
    · rw [h]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [h]; exact Or.inl rfl
  · rcases h with rfl | h
    · exact inP_iter a b h₂ h₃ hFf n _ (Or.inl rfl)
    · rw [mem_singleton_iff] at h; rw [h]
      exact inP_iter a b h₂ h₃ hFf n _ (Or.inr (Or.inr (Or.inl rfl)))

theorem d1_ne_of_notMem (a b : ℝ) (ha : 4 < a) :
    ∀ (n : ℕ) (x : ℝ), x ∈ Icc (Fconj a b (yr a)) (Fconj a b (yl a)) → x ∉ Z a b n →
      d1 a b n x ≠ 0
  | 0, x, _, _ => by simp [d1]
  | n + 1, x, hx, hZ => by
    have h1 : x ∉ Z a b n := fun h => hZ (Z_mono a b n h)
    have h2 := d1_ne_of_notMem a b ha n x hx h1
    have h3 : D1 a ((Fconj a b)^[n] x) ≠ 0 := by
      apply D1_ne a _ ha
      · intro h; exact hZ (Or.inl ⟨hx, n, by omega, Or.inl h⟩)
      · intro h; exact hZ (Or.inl ⟨hx, n, by omega, Or.inr h⟩)
    simp only [d1]
    exact mul_ne_zero h3 h2

theorem pre_point_finite (a b : ℝ) (hm1 : StrictMonoOn (Fconj a b) (Iic (yl a)))
    (hm2 : StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)))
    (hm3 : StrictMonoOn (Fconj a b) (Ici (yr a))) (c : ℝ) :
    {x | Fconj a b x = c}.Finite := by
  have hsub : {x | Fconj a b x = c} ⊆ ({x | x ∈ Iic (yl a) ∧ Fconj a b x = c} ∪
      {x | x ∈ Icc (yl a) (yr a) ∧ Fconj a b x = c}) ∪ {x | x ∈ Ici (yr a) ∧ Fconj a b x = c} := by
    intro x hx
    rcases le_or_gt x (yl a) with h | h
    · exact Or.inl (Or.inl ⟨h, hx⟩)
    rcases le_or_gt x (yr a) with h' | h'
    · exact Or.inl (Or.inr ⟨⟨h.le, h'⟩, hx⟩)
    · exact Or.inr ⟨h'.le, hx⟩
  refine Set.Finite.subset (((Set.Subsingleton.finite ?_).union (Set.Subsingleton.finite ?_)).union
    (Set.Subsingleton.finite ?_)) hsub
  · intro x hx y hy; exact hm1.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  · intro x hx y hy; exact hm2.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  · intro x hx y hy; exact hm3.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)

theorem pre_finite (a b : ℝ) (hm1 : StrictMonoOn (Fconj a b) (Iic (yl a)))
    (hm2 : StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)))
    (hm3 : StrictMonoOn (Fconj a b) (Ici (yr a))) (A : Set ℝ) (hA : A.Finite) :
    ∀ k : ℕ, {x | (Fconj a b)^[k] x ∈ A}.Finite
  | 0 => by simpa using hA
  | k + 1 => by
    have ih := pre_finite a b hm1 hm2 hm3 A hA k
    have : {x | (Fconj a b)^[k + 1] x ∈ A} ⊆ ⋃ y ∈ {x | (Fconj a b)^[k] x ∈ A},
        {x | Fconj a b x = y} := by
      intro x hx
      simp only [mem_setOf_eq, Function.iterate_succ_apply] at hx
      exact mem_biUnion hx rfl
    exact Set.Finite.subset (ih.biUnion fun y _ => pre_point_finite a b hm1 hm2 hm3 y) this

theorem Z_finite (a b : ℝ) (hm1 : StrictMonoOn (Fconj a b) (Iic (yl a)))
    (hm2 : StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)))
    (hm3 : StrictMonoOn (Fconj a b) (Ici (yr a))) (n : ℕ) : (Z a b n).Finite := by
  apply Set.Finite.union _ (Set.toFinite _)
  have : {x | x ∈ Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∧
      ∃ k < n, (Fconj a b)^[k] x = yl a ∨ (Fconj a b)^[k] x = yr a} ⊆
      ⋃ k ∈ Iio n, {x | (Fconj a b)^[k] x ∈ ({yl a, yr a} : Set ℝ)} := by
    rintro x ⟨_, k, hk, h⟩
    refine mem_biUnion (show k ∈ Iio n from hk) ?_
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  exact Set.Finite.subset ((Set.finite_Iio n).biUnion fun k _ =>
    pre_finite a b hm1 hm2 hm3 _ (Set.toFinite _) k) this

end DensAux

namespace DensAux
open NatInvMeasMWU MisiF MisiConvex

/-- Generic density bound on an open interval, from the closed-interval version by limits. -/
theorem open_density (G e e1 e2 : ℝ → ℝ) (u v : ℝ) (huv : u < v)
    (hG : ∀ x, HasDerivAt G (e x) x) (he : ∀ x, HasDerivAt e (e1 x) x)
    (he1 : ∀ x, HasDerivAt e1 (e2 x) x) (hpos : ∀ x ∈ Ioo u v, 0 < e x)
    (hS : ∀ x ∈ Ioo u v, 2 * e x * e2 x ≤ 3 * e1 x ^ 2) (x : ℝ) (hx : x ∈ Ioo u v) :
    min (G x - G u) (G v - G x) ≤ e x * (v - u) := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  have key : ∀ u' v', u < u' → u' < x → x < v' → v' < v →
      min (G x - G u') (G v' - G x) ≤ e x * (v - u) := by
    intro u' v' h1 h2 h3 h4
    have hsub : Icc u' v' ⊆ Ioo u v := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hconv := psi_convex e e1 e2 u' v' (fun y _ => he y) (fun y _ => he1 y)
      (fun y hy => hpos y (hsub hy)) (fun y hy => hS y (hsub hy))
    have := density_bound G e u' v' (fun y _ => hG y) (fun y hy => hpos y (hsub hy)) hconv x
      ⟨h2.le, h3.le⟩
    have hex := hpos x hx
    exact this.trans (by nlinarith)
  -- limit in v'
  have step : ∀ v', x < v' → v' < v → min (G x - G u) (G v' - G x) ≤ e x * (v - u) := by
    intro v' h3 h4
    have ht : Tendsto (fun u' => min (G x - G u') (G v' - G x)) (𝓝[>] u)
        (𝓝 (min (G x - G u) (G v' - G x))) := by
      have : Continuous (fun u' => min (G x - G u') (G v' - G x)) := by fun_prop
      exact this.continuousWithinAt.tendsto
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with u' hu'
    exact key u' v' hu'.1 hu'.2 h3 h4
  have ht : Tendsto (fun v' => min (G x - G u) (G v' - G x)) (𝓝[<] v)
      (𝓝 (min (G x - G u) (G v - G x))) := by
    have : Continuous (fun v' => min (G x - G u) (G v' - G x)) := by fun_prop
    exact this.continuousWithinAt.tendsto
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hx.2] with v' hv'
  exact step v' hv'.1 hv'.2

theorem d1_cont (a b : ℝ) (n : ℕ) : Continuous (d1 a b n) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_d1 a b n y).continuousAt

theorem iter_cont (a b : ℝ) (n : ℕ) : Continuous ((Fconj a b)^[n]) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_iter a b n y).continuousAt

theorem lap_sign (a b : ℝ) (n : ℕ) (u v : ℝ) (h : ∀ x ∈ Ioo u v, d1 a b n x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Ioo u v, 0 < σ * d1 a b n x := by
  by_cases hpos : ∀ x ∈ Ioo u v, 0 < d1 a b n x
  · exact ⟨1, Or.inl rfl, fun x hx => by simpa using hpos x hx⟩
  refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
  push Not at hpos
  obtain ⟨x1, hx1, h1⟩ := hpos
  have h1' : d1 a b n x1 < 0 := lt_of_le_of_ne h1 (h x1 hx1)
  by_contra hcon
  have h2 : 0 < d1 a b n x := by
    have := h x hx
    rcases lt_or_gt_of_ne this with h' | h'
    · exfalso; apply hcon; linarith
    · exact h'
  have hivt := intermediate_value_uIcc (a := x1) (b := x) (d1_cont a b n).continuousOn
  obtain ⟨c, hc, hc0⟩ := hivt (show (0 : ℝ) ∈ uIcc (d1 a b n x1) (d1 a b n x) by
    rw [mem_uIcc]; left; exact ⟨h1'.le, h2.le⟩)
  have hcI : c ∈ Ioo u v := (ordConnected_Ioo.uIcc_subset hx1 hx) hc
  exact h c hcI hc0

theorem two_d1d3 (a b : ℝ) (ha : 4 < a) (n : ℕ) (x : ℝ) (h : d1 a b n x ≠ 0) :
    2 * d1 a b n x * d3 a b n x ≤ 3 * d2 a b n x ^ 2 := by
  have hS := SchN_nonpos a b ha n x h
  have key : d1 a b n x * d3 a b n x - 3 / 2 * d2 a b n x ^ 2 = SchN a b n x * d1 a b n x ^ 2 := by
    simp only [SchN]; field_simp
  have : SchN a b n x * d1 a b n x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hS (sq_nonneg _)
  linarith

/-- Density bound on a lap of `F^n`. -/
theorem lap_bound (a b : ℝ) (ha : 4 < a) (n : ℕ) (u v : ℝ) (huv : u < v)
    (h : ∀ x ∈ Ioo u v, d1 a b n x ≠ 0) :
    (StrictMonoOn ((Fconj a b)^[n]) (Icc u v) ∨ StrictAntiOn ((Fconj a b)^[n]) (Icc u v)) ∧
    ∀ x ∈ Ioo u v, min (|(Fconj a b)^[n] x - (Fconj a b)^[n] u|)
      (|(Fconj a b)^[n] v - (Fconj a b)^[n] x|) ≤ |d1 a b n x| * (v - u) := by
  obtain ⟨σ, hσ, hpos⟩ := lap_sign a b n u v h
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set g := (Fconj a b)^[n] with hg
  have hG : ∀ x, HasDerivAt (fun y => σ * g y) (σ * d1 a b n x) x :=
    fun x => (hasDerivAt_iter a b n x).const_mul σ
  have hmono : StrictMonoOn (fun y => σ * g y) (Icc u v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc u v)
    · exact ((iter_cont a b n).const_smul σ).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hG x).deriv]
      exact hpos x hx
  refine ⟨?_, ?_⟩
  · rcases hσ with rfl | rfl
    · left; intro x hx y hy hxy; have := hmono hx hy hxy; simp only [one_mul] at this; exact this
    · right; intro x hx y hy hxy; have := hmono hx hy hxy; simp only [neg_one_mul] at this
      linarith
  intro x hx
  have hb := open_density (fun y => σ * g y) (fun y => σ * d1 a b n y) (fun y => σ * d2 a b n y)
    (fun y => σ * d3 a b n y) u v huv hG (fun y => (hasDerivAt_d1 a b n y).const_mul σ)
    (fun y => (hasDerivAt_d2 a b n y).const_mul σ) hpos (fun y hy => by
      have := two_d1d3 a b ha n y (h y hy)
      have e : 2 * (σ * d1 a b n y) * (σ * d3 a b n y) = (σ * σ) * (2 * d1 a b n y * d3 a b n y) := by
        ring
      have e2 : 3 * (σ * d2 a b n y) ^ 2 = (σ * σ) * (3 * d2 a b n y ^ 2) := by ring
      rw [e, e2, hσ2, one_mul, one_mul]; exact this) x hx
  -- (no beta needed)
  have hux : σ * g u < σ * g x := hmono ⟨le_rfl, huv.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  have hxv : σ * g x < σ * g v := hmono ⟨hx.1.le, hx.2.le⟩ ⟨huv.le, le_rfl⟩ hx.2
  have habs : ∀ t, |t| = |σ * t| := by
    intro t; rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
  rw [habs (g x - g u), habs (g v - g x), habs (d1 a b n x),
    abs_of_pos (by linarith : 0 < σ * (g x - g u)), abs_of_pos (by linarith : 0 < σ * (g v - g x)),
    abs_of_pos (hpos x hx)]
  have e1 : σ * (g x - g u) = σ * g x - σ * g u := by ring
  have e2 : σ * (g v - g x) = σ * g v - σ * g x := by ring
  rw [e1, e2]
  exact hb

end DensAux

namespace KLAux
open NatInvMeasMWU MisiF MisiConvex DensAux

theorem Z_sub_K (a b : ℝ) (hp05 : Fconj a b (yr a) < Fconj a b (yl a)) (n : ℕ) (z : ℝ)
    (hz : z ∈ Z a b n) : z ∈ Icc (Fconj a b (yr a)) (Fconj a b (yl a)) := by
  rcases hz with ⟨hzK, _⟩ | h
  · exact hzK
  · rcases h with rfl | h
    · exact ⟨le_rfl, hp05.le⟩
    · rw [mem_singleton_iff] at h; rw [h]; exact ⟨hp05.le, le_rfl⟩

theorem lap_exists (a b : ℝ) (hm1 : StrictMonoOn (Fconj a b) (Iic (yl a)))
    (hm2 : StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)))
    (hm3 : StrictMonoOn (Fconj a b) (Ici (yr a)))
    (hp05 : Fconj a b (yr a) < Fconj a b (yl a)) (n : ℕ) (x : ℝ)
    (hxK : x ∈ Icc (Fconj a b (yr a)) (Fconj a b (yl a))) (hxZ : x ∉ Z a b n) :
    ∃ z z' : ℝ, z < x ∧ x < z' ∧ z ∈ Z a b n ∧ z' ∈ Z a b n ∧
      Fconj a b (yr a) ≤ z ∧ z' ≤ Fconj a b (yl a) ∧ ∀ y ∈ Ioo z z', y ∉ Z a b n := by
  have hZf := Z_finite a b hm1 hm2 hm3 n
  set Zs := hZf.toFinset with hZs
  have memZs : ∀ w, w ∈ Zs ↔ w ∈ Z a b n := fun w => Set.Finite.mem_toFinset hZf
  have hp0Z : Fconj a b (yr a) ∈ Z a b n := Or.inr (Or.inl rfl)
  have hp5Z : Fconj a b (yl a) ∈ Z a b n := Or.inr (Or.inr rfl)
  have hx0 : Fconj a b (yr a) < x := lt_of_le_of_ne hxK.1 (fun h => hxZ (h ▸ hp0Z))
  have hx5 : x < Fconj a b (yl a) := lt_of_le_of_ne hxK.2 (fun h => hxZ (h ▸ hp5Z))
  have hT1 : (Zs.filter (fun w => w < x)).Nonempty :=
    ⟨_, Finset.mem_filter.2 ⟨(memZs _).2 hp0Z, hx0⟩⟩
  have hT2 : (Zs.filter (fun w => x < w)).Nonempty :=
    ⟨_, Finset.mem_filter.2 ⟨(memZs _).2 hp5Z, hx5⟩⟩
  set z := (Zs.filter (fun w => w < x)).max' hT1 with hzdef
  set z' := (Zs.filter (fun w => x < w)).min' hT2 with hz'def
  have hzm := Finset.max'_mem _ hT1
  have hz'm := Finset.min'_mem _ hT2
  rw [← hzdef] at hzm
  rw [← hz'def] at hz'm
  have hzZ : z ∈ Z a b n := (memZs _).1 (Finset.mem_filter.1 hzm).1
  have hz'Z : z' ∈ Z a b n := (memZs _).1 (Finset.mem_filter.1 hz'm).1
  refine ⟨z, z', (Finset.mem_filter.1 hzm).2, (Finset.mem_filter.1 hz'm).2, hzZ, hz'Z,
    (Z_sub_K a b hp05 n z hzZ).1, (Z_sub_K a b hp05 n z' hz'Z).2, fun y hy hyZ => ?_⟩
  rcases lt_trichotomy y x with h | h | h
  · have : y ≤ z := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨(memZs _).2 hyZ, h⟩)
    linarith [hy.1]
  · exact hxZ (h ▸ hyZ)
  · have : z' ≤ y := Finset.min'_le _ _ (Finset.mem_filter.2 ⟨(memZs _).2 hyZ, h⟩)
    linarith [hy.2]

end KLAux

open KLAux DensAux NatInvMeasMWU MisiF MisiConvex in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ (δ : ℝ) (n : ℕ) (x : ℝ), 0 < δ → x ∈ Icc (Fconj a b (yr a)) (Fconj a b (yl a)) →
      (3 * δ ≤ |(Fconj a b)^[n] x - Fconj a b (yr a)| ∧ 3 * δ ≤ |(Fconj a b)^[n] x - yl a| ∧
        3 * δ ≤ |(Fconj a b)^[n] x - Fconj a b (yl a)| ∧
        3 * δ ≤ |(Fconj a b)^[n] x - Fconj a b (Fconj a b (yl a))| ∧
        3 * δ ≤ |(Fconj a b)^[n] x - yf a b|) →
      ∃ s t : ℝ, Fconj a b (yr a) ≤ s ∧ s ≤ x ∧ x ≤ t ∧ t ≤ Fconj a b (yl a) ∧
        InjOn ((Fconj a b)^[n]) (Icc s t) ∧
        (Fconj a b)^[n] '' Icc s t = Icc ((Fconj a b)^[n] x - δ) ((Fconj a b)^[n] x + δ) ∧
        ∀ y ∈ Icc s t, ∀ w ∈ Icc s t,
          |deriv ((Fconj a b)^[n]) y| ≤ 9 * |deriv ((Fconj a b)^[n]) w| := by
  intro δ n x hδ hxK hfar
  obtain ⟨hyl, hyr, h01, h1l, hlf, hf0, hr5, hFf, hm1, hm2, hm3, hK⟩ :=
    claim_5_3_2_core_facts a b ha₁ ha₂ hb₁ hb₂ h₂
  have ha : 4 < a := by linarith
  have h2' : Fconj a b (Fconj a b (yr a)) = yl a := h₂
  have h3' : Fconj a b (Fconj a b (Fconj a b (yl a))) = yf a b := h₃
  have hp05 : Fconj a b (yr a) < Fconj a b (yl a) := by linarith
  set g := (Fconj a b)^[n] with hg
  have hfarP : ∀ p, inP a b p → 3 * δ ≤ |g x - p| := by
    intro p hp
    obtain ⟨e0, e1, e2, e3, e4⟩ := hfar
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  have hxZ : x ∉ Z a b n := by
    intro hZ
    have := hfarP _ (Z_endpoint a b h2' h3' hFf n x hZ)
    rw [sub_self, abs_zero] at this
    linarith
  obtain ⟨z, z', hzx, hxz', hzZ, hz'Z, hz0, hz'5, hlapZ⟩ :=
    lap_exists a b hm1 hm2 hm3 hp05 n x hxK hxZ
  have hzz' : z < z' := hzx.trans hxz'
  have hlapK : ∀ y ∈ Ioo z z', y ∈ Icc (Fconj a b (yr a)) (Fconj a b (yl a)) :=
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hd1 : ∀ y ∈ Ioo z z', d1 a b n y ≠ 0 :=
    fun y hy => d1_ne_of_notMem a b ha n y (hlapK y hy) (hlapZ y hy)
  obtain ⟨σ, hσ, hpos⟩ := lap_sign a b n z z' hd1
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have habsσ : ∀ u, |σ * u| = |u| := by
    intro u; rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
  set h : ℝ → ℝ := fun y => σ * g y with hh
  have hG : ∀ y, HasDerivAt h (σ * d1 a b n y) y :=
    fun y => (hasDerivAt_iter a b n y).const_mul σ
  have hhc : Continuous h := continuous_const.mul (iter_cont a b n)
  have hmono : StrictMonoOn h (Icc z z') := by
    apply strictMonoOn_of_deriv_pos (convex_Icc z z') hhc.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    rw [(hG y).deriv]
    exact hpos y hy
  have mz : z ∈ Icc z z' := ⟨le_rfl, hzz'.le⟩
  have mz' : z' ∈ Icc z z' := ⟨hzz'.le, le_rfl⟩
  have mx : x ∈ Icc z z' := ⟨hzx.le, hxz'.le⟩
  have hLd : 3 * δ ≤ h x - h z := by
    have := hfarP _ (Z_endpoint a b h2' h3' hFf n z hzZ)
    have hlt : h z < h x := hmono mz mx hzx
    rw [← habsσ, show σ * (g x - g z) = h x - h z by simp only [hh]; ring,
      abs_of_pos (by linarith)] at this
    exact this
  have hRd : 3 * δ ≤ h z' - h x := by
    have := hfarP _ (Z_endpoint a b h2' h3' hFf n z' hz'Z)
    have hlt : h x < h z' := hmono mx mz' hxz'
    rw [abs_sub_comm, ← habsσ, show σ * (g z' - g x) = h z' - h x by simp only [hh]; ring,
      abs_of_pos (by linarith)] at this
    exact this
  have ivt1 : ∀ c, h z ≤ c → c ≤ h x → ∃ y ∈ Icc z x, h y = c := fun c c1 c2 =>
    intermediate_value_Icc hzx.le hhc.continuousOn ⟨c1, c2⟩
  have ivt2 : ∀ c, h x ≤ c → c ≤ h z' → ∃ y ∈ Icc x z', h y = c := fun c c1 c2 =>
    intermediate_value_Icc hxz'.le hhc.continuousOn ⟨c1, c2⟩
  obtain ⟨s1, hs1, es1⟩ := ivt1 (h x - 2 * δ) (by linarith) (by linarith)
  obtain ⟨s, hs, es⟩ := ivt1 (h x - δ) (by linarith) (by linarith)
  obtain ⟨t, ht, et⟩ := ivt2 (h x + δ) (by linarith) (by linarith)
  obtain ⟨t1, ht1, et1⟩ := ivt2 (h x + 2 * δ) (by linarith) (by linarith)
  have L1 : ∀ y ∈ Icc z x, y ∈ Icc z z' := fun y hy => ⟨hy.1, hy.2.trans hxz'.le⟩
  have L2 : ∀ y ∈ Icc x z', y ∈ Icc z z' := fun y hy => ⟨hzx.le.trans hy.1, hy.2⟩
  have hzs1 : z < s1 := lt_of_le_of_ne hs1.1 (fun e => by rw [← e] at es1; linarith)
  have ht1z' : t1 < z' := lt_of_le_of_ne ht1.2 (fun e => by rw [e] at et1; linarith)
  have hs1s : s1 < s := (hmono.lt_iff_lt (L1 s1 hs1) (L1 s hs)).1 (by linarith)
  have htt1 : t < t1 := (hmono.lt_iff_lt (L2 t ht) (L2 t1 ht1)).1 (by linarith)
  have hst : s ≤ t := hs.2.trans ht.1
  have hsub : Icc s1 t1 ⊆ Ioo z z' := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsubst : Icc s t ⊆ Icc z z' := fun y hy =>
    ⟨by linarith [hy.1, hs.1], by linarith [hy.2, ht.2]⟩
  have hconv := psi_convex (fun y => σ * d1 a b n y) (fun y => σ * d2 a b n y)
    (fun y => σ * d3 a b n y) s1 t1 (fun y _ => (hasDerivAt_d1 a b n y).const_mul σ)
    (fun y _ => (hasDerivAt_d2 a b n y).const_mul σ) (fun y hy => hpos y (hsub hy))
    (fun y hy => by
      have := two_d1d3 a b ha n y (hd1 y (hsub hy))
      have e : 2 * (σ * d1 a b n y) * (σ * d3 a b n y) =
          (σ * σ) * (2 * d1 a b n y * d3 a b n y) := by ring
      have e2 : 3 * (σ * d2 a b n y) ^ 2 = (σ * σ) * (3 * d2 a b n y ^ 2) := by ring
      rw [e, e2, hσ2, one_mul, one_mul]; exact this)
  have hkoebe := koebe h (fun y => σ * d1 a b n y) s1 s t t1 (1 / 2) hs1s.le hst htt1.le
    (by norm_num) (fun y _ => hG y) (fun y hy => hpos y (hsub hy)) hconv
    (by rw [es, et, es1]; linarith) (by rw [es, et, et1]; linarith)
  have hderiv : ∀ y ∈ Icc s t, |deriv g y| = σ * d1 a b n y := by
    intro y hy
    rw [(hasDerivAt_iter a b n y).deriv, ← habsσ, abs_of_pos (hpos y (hsub ⟨by linarith [hy.1],
      by linarith [hy.2]⟩))]
  refine ⟨s, t, hz0.trans hs.1, hs.2, ht.1, ht.2.trans hz'5, ?_, ?_, ?_⟩
  · intro y1 hy1 y2 hy2 he
    apply hmono.injOn (hsubst hy1) (hsubst hy2)
    simp only [hh]
    rw [he]
  · ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : h s ≤ h y := hmono.monotoneOn (hsubst ⟨le_rfl, hst⟩) (hsubst hy) hy.1
      have h2 : h y ≤ h t := hmono.monotoneOn (hsubst hy) (hsubst ⟨hst, le_rfl⟩) hy.2
      rw [es] at h1
      rw [et] at h2
      have hb : |h y - h x| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
      rw [show h y - h x = σ * (g y - g x) by simp only [hh]; ring, habsσ] at hb
      exact ⟨by linarith [(abs_le.1 hb).1], by linarith [(abs_le.1 hb).2]⟩
    · intro hv
      have hσv : σ * v ∈ Icc (h s) (h t) := by
        rw [es, et]
        have hb : |σ * v - h x| ≤ δ := by
          rw [show σ * v - h x = σ * (v - g x) by simp only [hh]; ring, habsσ]
          exact abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
        exact ⟨by linarith [(abs_le.1 hb).1], by linarith [(abs_le.1 hb).2]⟩
      obtain ⟨y, hy, ey⟩ := intermediate_value_Icc hst hhc.continuousOn hσv
      refine ⟨y, hy, ?_⟩
      have : σ * (σ * g y) = σ * (σ * v) := by simp only [hh] at ey; rw [ey]
      rw [← mul_assoc, ← mul_assoc, hσ2, one_mul, one_mul] at this
      exact this
  · intro y hy w hw
    rw [hderiv y hy, hderiv w hw]
    have := hkoebe y w hy hw
    norm_num at this ⊢
    linarith
