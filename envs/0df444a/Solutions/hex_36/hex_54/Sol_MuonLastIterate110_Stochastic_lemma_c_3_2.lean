-- Prove2me | solution 2 for MuonLastIterate110.Stochastic.lemma_c_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:25:51.088846+00:00
-- url     : https://prove2.me/submissions/318fc47b-733e-44cb-8734-b63d894c30b6

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon

open Filter Topology

namespace MuonLastIterate110.Stochastic.C3

lemma psi_diff (ε : ℝ) (hε : 0 ≤ ε) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ k, 0 ≤ k ∧ k ≤ 1 ∧ psi ε x - psi ε y = (x - y) * k := by
  rcases hε.lt_or_eq with hε | hε
  · refine ⟨(x * y + ε * x + ε * y) / ((x + ε) * (y + ε)), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; nlinarith [sq_nonneg ε]
    · unfold psi
      have h1 : x + ε ≠ 0 := by positivity
      have h2 : y + ε ≠ 0 := by positivity
      field_simp
      ring
  · subst hε
    refine ⟨1, zero_le_one, le_rfl, ?_⟩
    have h0 : ∀ z : ℝ, 0 ≤ z → psi 0 z = z := by
      intro z hz; unfold psi; rcases hz.lt_or_eq with hz | hz
      · rw [add_zero]; field_simp
      · subst hz; simp
    rw [h0 x hx, h0 y hy, mul_one]

lemma psi_nonneg (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ psi ε x :=
  div_nonneg (sq_nonneg _) (by linarith)

lemma psi_pos (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) (hx : 0 < x) : 0 < psi ε x :=
  div_pos (by positivity) (by linarith)

lemma sum_Icc_shift (η : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, η t = ∑ t ∈ Finset.range T, η (t + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem main (ε : ℝ) (hε : 0 ≤ ε) (h η : ℕ → ℝ)
    (hh : ∀ t : ℕ, 1 ≤ t → 0 ≤ h t) (hη : ∀ t : ℕ, 1 ≤ t → 0 < η t)
    (hdiv : Tendsto (fun T : ℕ => ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hsq : Summable (fun t : ℕ => η (t + 1) ^ 2))
    (C : ℝ) (hC : 0 ≤ C)
    (hsum : Summable (fun t : ℕ => η (t + 1) * psi ε (h (t + 1))))
    (hreg : ∀ t : ℕ, 1 ≤ t → |h (t + 1) - h t| ≤ C * η t) :
    Tendsto h atTop (𝓝 0) := by
  set f : ℕ → ℝ := fun t => psi ε (h (t + 1)) with hf
  have hf0 : ∀ t, 0 ≤ f t := fun t => psi_nonneg ε hε _ (hh _ (by omega))
  have hfl : ∀ t, |f (t + 1) - f t| ≤ C * η (t + 1) := by
    intro t
    obtain ⟨k, hk0, hk1, hk⟩ :=
      psi_diff ε hε (h (t + 1 + 1)) (h (t + 1)) (hh _ (by omega)) (hh _ (by omega))
    have := hreg (t + 1) (by omega)
    simp only [hf]
    rw [hk, abs_mul, abs_of_nonneg hk0]
    calc |h (t + 1 + 1) - h (t + 1)| * k ≤ |h (t + 1 + 1) - h (t + 1)| * 1 := by
          gcongr
      _ ≤ C * η (t + 1) := by simpa using this
  have hdiff : ∀ t, |f (t + 1) ^ 2 - f t ^ 2|
      ≤ 2 * C * (η (t + 1) * f t) + C ^ 2 * η (t + 1) ^ 2 := by
    intro t
    have h1 := hfl t
    have e : f (t + 1) ^ 2 - f t ^ 2 = (f (t + 1) - f t) * (f (t + 1) + f t) := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith [hf0 t, hf0 (t + 1)] : 0 ≤ f (t + 1) + f t)]
    have h2 : f (t + 1) + f t ≤ 2 * f t + C * η (t + 1) := by
      have := (abs_le.mp h1).2; linarith
    have hη1 := (hη (t + 1) (by omega)).le
    calc |f (t + 1) - f t| * (f (t + 1) + f t)
        ≤ (C * η (t + 1)) * (2 * f t + C * η (t + 1)) :=
          mul_le_mul h1 h2 (by linarith [hf0 t, hf0 (t + 1)]) (by positivity)
      _ = _ := by ring
  have hS : Summable (fun t => f (t + 1) ^ 2 - f t ^ 2) := by
    refine Summable.of_norm_bounded ((hsum.mul_left (2 * C)).add (hsq.mul_left (C ^ 2))) ?_
    intro t; rw [Real.norm_eq_abs]
    have := hdiff t
    simpa [hf, mul_assoc] using this
  obtain ⟨L, hL⟩ := hS
  have hconv : Tendsto (fun t => f t ^ 2) atTop (𝓝 (f 0 ^ 2 + L)) := by
    have h3 := hL.tendsto_sum_nat
    have e : ∀ t, ∑ i ∈ Finset.range t, (f (i + 1) ^ 2 - f i ^ 2) = f t ^ 2 - f 0 ^ 2 :=
      fun t => Finset.sum_range_sub (fun i => f i ^ 2) t
    simp_rw [e] at h3
    have h4 := h3.const_add (f 0 ^ 2)
    simpa using h4
  have hℓ : f 0 ^ 2 + L = 0 := by
    by_contra hne
    have hpos : 0 < f 0 ^ 2 + L :=
      lt_of_le_of_ne (ge_of_tendsto' hconv (fun t => sq_nonneg _)) (Ne.symm hne)
    set ℓ := f 0 ^ 2 + L with hℓdef
    have hev : ∀ᶠ t in atTop, ℓ / 2 < f t ^ 2 := hconv.eventually (lt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    set c := Real.sqrt (ℓ / 2) with hc
    have hcpos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc2 : c ^ 2 = ℓ / 2 := Real.sq_sqrt (by linarith)
    have hcf : ∀ t, N ≤ t → c ≤ f t := by
      intro t ht
      have := hN t ht
      nlinarith [hf0 t]
    have hsumη : Summable (fun t => η (t + N + 1)) := by
      have hs2 : Summable (fun t => (1 / c) * (η (t + N + 1) * f (t + N))) :=
        ((summable_nat_add_iff N).mpr hsum).mul_left (1 / c) |>.congr (by intro t; simp [hf])
      refine Summable.of_nonneg_of_le (fun t => (hη _ (by omega)).le) ?_ hs2
      intro t
      have h5 := hcf (t + N) (by omega)
      have h6 := (hη (t + N + 1) (by omega)).le
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hcpos]
      nlinarith
    have hsumη' : Summable (fun t => η (t + 1)) := by
      exact (summable_nat_add_iff (f := fun t => η (t + 1)) N).mp hsumη
    have hb : ∀ T, ∑ t ∈ Finset.Icc 1 T, η t ≤ ∑' t, η (t + 1) := by
      intro T
      rw [sum_Icc_shift]
      exact hsumη'.sum_le_tsum _ (fun i _ => (hη _ (by omega)).le)
    obtain ⟨T, hT⟩ := (hdiv.eventually (eventually_gt_atTop (∑' t, η (t + 1)))).exists
    linarith [hb T]
  have hf2 : Tendsto (fun t => f t ^ 2) atTop (𝓝 0) := by rw [← hℓ]; exact hconv
  have hfz : Tendsto f atTop (𝓝 0) := by
    have := hf2.sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr (fun t => ?_)
    exact Real.sqrt_sq (hf0 t)
  have hh1 : Tendsto (fun t => h (t + 1)) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall (fun t => lt_of_lt_of_le ha (hh _ (by omega))), ?_⟩
    intro d hd
    have hpd := psi_pos ε hε d hd
    filter_upwards [hfz.eventually (gt_mem_nhds hpd)] with t ht
    by_contra hge
    push Not at hge
    obtain ⟨k, hk0, -, hk⟩ := psi_diff ε hε (h (t + 1)) d (hh _ (by omega)) hd.le
    have : psi ε d ≤ psi ε (h (t + 1)) := by nlinarith [mul_nonneg (sub_nonneg.mpr hge) hk0]
    simp only [hf] at ht
    linarith
  exact (tendsto_add_atTop_iff_nat 1).mp hh1

end MuonLastIterate110.Stochastic.C3

open MuonLastIterate110.Stochastic

theorem solution (ε : ℝ) (hε : 0 ≤ ε) (h η : ℕ → ℝ)
    (hh : ∀ t : ℕ, 1 ≤ t → 0 ≤ h t) (hη : ∀ t : ℕ, 1 ≤ t → 0 < η t)
    (hdiv : Tendsto (fun T : ℕ => ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hsq : Summable (fun t : ℕ => η (t + 1) ^ 2))
    (C : ℝ) (hC : 0 ≤ C)
    (hsum : Summable (fun t : ℕ => η (t + 1) * psi ε (h (t + 1))))
    (hreg : ∀ t : ℕ, 1 ≤ t → |h (t + 1) - h t| ≤ C * η t) :
    Tendsto h atTop (𝓝 0) :=
  MuonLastIterate110.Stochastic.C3.main ε hε h η hh hη hdiv hsq C hC hsum hreg
