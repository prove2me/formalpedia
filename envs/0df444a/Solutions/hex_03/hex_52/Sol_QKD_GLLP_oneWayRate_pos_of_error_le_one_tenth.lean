-- Prove2me | solution 1 for QKD.GLLP.oneWayRate_pos_of_error_le_one_tenth
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:46:04.682231+00:00
-- url     : https://prove2.me/submissions/88e25d69-e28f-4208-a581-427e8f0cad75

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

/-!
# The entropy-gap bounds of Gottesman-Lo-Lutkenhaus-Preskill, eqs. (21)-(22)

`entropyGap d` is the unique `f` in `[0,1/2]` with `H(1/2 - f) + H(d) = 1` (binary entropy in
bits). The two displayed bounds of the source are `f^2 <= (log 2 / 2) * H(d)` and
`f <= sqrt((d/2) * log (e/d))`.

The first is Pinsker's inequality for a Bernoulli pair, which Mathlib does not have, so it is
proved here from two monotonicity arguments; the second follows from it together with the
elementary envelope `h(d) <= d * log (e/d)` for the natural-log entropy.
-/

namespace QKDEntropyGap

open Real Set QAlgorithms QAlgorithms.Papers.Independent.Intake100.P99

/-! ### Pinsker's inequality for the binary entropy -/

/-- `2t ≤ log (1+t) - log (1-t)` for `t ∈ [0,1)`: the derivative of the right side minus the
left is `2/(1-t²) - 2 ≥ 0`. -/
theorem two_mul_le_log_sub_log {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by
  set F : ℝ → ℝ := fun s => Real.log (1 + s) - Real.log (1 - s) - 2 * s with hFdef
  have hd : ∀ s : ℝ, -1 < s → s < 1 →
      HasDerivAt F (1 / (1 + s) - -1 / (1 - s) - 2) s := by
    intro s h1 h2
    have h1' : (1 : ℝ) + s ≠ 0 := by intro h; linarith
    have h2' : (1 : ℝ) - s ≠ 0 := by intro h; linarith
    have a1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    have a2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have b1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := a1.log h1'
    have b2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - s)) s := a2.log h2'
    have b3 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact (b1.sub b2).sub b3
  have hmono : MonotoneOn F (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro x hx
      exact ((hd x (by cases hx with | intro h1 h2 => linarith)
        (by cases hx with | intro h1 h2 => linarith)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hd x (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : (0 : ℝ) < x := hx.1
      have hx2 : x < 1 := lt_of_lt_of_le hx.2 (le_of_lt ht1)
      have h1 : (0 : ℝ) < 1 + x := by linarith
      have h2 : (0 : ℝ) < 1 - x := by linarith
      rw [(hd x (by linarith) (by linarith)).deriv]
      have key : 1 / (1 + x) - -1 / (1 - x) - 2 = (2 * x ^ 2) / ((1 + x) * (1 - x)) := by
        field_simp
        ring
      rw [key]
      exact div_nonneg (by positivity) (le_of_lt (mul_pos h1 h2))
  have h0 : F 0 = 0 := by simp [hFdef]
  have := hmono (Set.left_mem_Icc.2 ht0) (Set.right_mem_Icc.2 ht0) ht0
  rw [h0] at this
  simp only [hFdef] at this
  linarith

/-- `t² ≤ (1-t) log (1-t) + (1+t) log (1+t)` for `t ∈ [0,1)`. -/
theorem sq_le_entropy_sum {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 ≤ (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) := by
  set G : ℝ → ℝ := fun s => (1 - s) * Real.log (1 - s) + (1 + s) * Real.log (1 + s) - s ^ 2
    with hGdef
  have hd : ∀ s : ℝ, -1 < s → s < 1 →
      HasDerivAt G (Real.log (1 + s) - Real.log (1 - s) - 2 * s) s := by
    intro s h1 h2
    have h1' : (1 : ℝ) + s ≠ 0 := by intro h; linarith
    have h2' : (1 : ℝ) - s ≠ 0 := by intro h; linarith
    have a1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    have a2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have b1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := a1.log h1'
    have b2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - s)) s := a2.log h2'
    have c2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
        (-1 * Real.log (1 - s) + (1 - s) * (-1 / (1 - s))) s := a2.mul b2
    have c1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x))
        (1 * Real.log (1 + s) + (1 + s) * (1 / (1 + s))) s := a1.mul b1
    have c3 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have raw := (c2.add c1).sub c3
    have heq : -1 * Real.log (1 - s) + (1 - s) * (-1 / (1 - s)) +
        (1 * Real.log (1 + s) + (1 + s) * (1 / (1 + s))) - 2 * s
        = Real.log (1 + s) - Real.log (1 - s) - 2 * s := by
      field_simp
      ring
    exact heq ▸ raw
  have hmono : MonotoneOn G (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro x hx
      exact ((hd x (by cases hx with | intro h1 h2 => linarith)
        (by cases hx with | intro h1 h2 => linarith)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hd x (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x (by linarith [hx.1]) (by linarith [hx.2])).deriv, sub_nonneg]
      exact two_mul_le_log_sub_log (le_of_lt hx.1) (by linarith [hx.2])
  have h0 : G 0 = 0 := by simp [hGdef]
  have := hmono (Set.left_mem_Icc.2 ht0) (Set.right_mem_Icc.2 ht0) ht0
  rw [h0] at this
  simp only [hGdef] at this
  linarith

/-- **Pinsker's inequality, Bernoulli case**: `H(1/2 - u) ≤ log 2 - 2u²` (natural log). -/
theorem binEntropy_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.binEntropy (1 / 2 - u) ≤ Real.log 2 - 2 * u ^ 2 := by
  rcases eq_or_lt_of_le hu1 with heq | hlt
  · rw [← heq]
    norm_num
    nlinarith [Real.log_two_gt_d9]
  · have h2u : 2 * u < 1 := by linarith
    have hpos1 : (0 : ℝ) < 1 - 2 * u := by linarith
    have hpos2 : (0 : ℝ) < 1 + 2 * u := by linarith
    have hp : (0 : ℝ) < 1 / 2 - u := by linarith
    have hq : (0 : ℝ) < 1 / 2 + u := by linarith
    have key := sq_le_entropy_sum (t := 2 * u) (by linarith) h2u
    have e1 : Real.log (1 / 2 - u) = Real.log (1 - 2 * u) - Real.log 2 := by
      rw [show (1 : ℝ) / 2 - u = (1 - 2 * u) / 2 by ring, Real.log_div (by linarith) (by norm_num)]
    have e2 : Real.log (1 / 2 + u) = Real.log (1 + 2 * u) - Real.log 2 := by
      rw [show (1 : ℝ) / 2 + u = (1 + 2 * u) / 2 by ring, Real.log_div (by linarith) (by norm_num)]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    rw [show (1 : ℝ) - (1 / 2 - u) = 1 / 2 + u by ring, e1, e2]
    nlinarith [key]

/-! ### The entropy gap is the solution of the defining equation -/


/-! ### The entropy gap solves its defining equation -/

theorem binEntropy2_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binEntropy2 p :=
  div_nonneg (Real.binEntropy_nonneg h0 h1) (le_of_lt (Real.log_pos (by norm_num)))

theorem binEntropy2_le_one (p : ℝ) : binEntropy2 p ≤ 1 := by
  rw [binEntropy2, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

/-- `entropyGap δ` is the unique solution in `[0,1/2]` of `H(1/2 - f) + H(δ) = 1`. -/
theorem entropyGap_spec {delta : ℝ} (h0 : 0 ≤ delta) (h1 : delta ≤ 1 / 2) :
    0 ≤ entropyGap delta ∧ entropyGap delta ≤ 1 / 2 ∧
      binEntropy2 (1 / 2 - entropyGap delta) + binEntropy2 delta = 1 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : Continuous (fun f : ℝ => binEntropy2 (1 / 2 - f)) := by
    simp only [binEntropy2]
    exact (Real.binEntropy_continuous.comp (continuous_const.sub continuous_id)).div_const _
  have hphi0 : binEntropy2 (1 / 2 - 0) = 1 := by
    simp only [sub_zero, binEntropy2, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
      Real.binEntropy_two_inv]
    exact div_self hlog2.ne'
  have hphih : binEntropy2 (1 / 2 - 1 / 2) = 0 := by
    norm_num [binEntropy2]
  -- the target value lies between the endpoint values
  have hc0 : 0 ≤ 1 - binEntropy2 delta := by linarith [binEntropy2_le_one delta]
  have hc1 : 1 - binEntropy2 delta ≤ 1 := by
    linarith [binEntropy2_nonneg h0 (by linarith : delta ≤ 1)]
  obtain ⟨f₀, hf₀mem, hf₀eq⟩ :
      ∃ f₀ ∈ Set.Icc (0 : ℝ) (1 / 2), binEntropy2 (1 / 2 - f₀) = 1 - binEntropy2 delta := by
    have hsub := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont.continuousOn
    rw [hphi0, hphih] at hsub
    obtain ⟨f₀, hmem, heq⟩ := hsub ⟨hc0, hc1⟩
    exact ⟨f₀, hmem, heq⟩
  have hS : {f : ℝ | 0 ≤ f ∧ f ≤ 1 / 2 ∧ binEntropy2 (1 / 2 - f) + binEntropy2 delta = 1}
      = {f₀} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hf₀mem.1, hf₀mem.2, by rw [hf₀eq]; ring⟩, ?_⟩
    rintro f ⟨hfa, hfb, hfc⟩
    have heq2 : Real.binEntropy (1 / 2 - f) = Real.binEntropy (1 / 2 - f₀) := by
      have e1 : binEntropy2 (1 / 2 - f) = binEntropy2 (1 / 2 - f₀) := by
        rw [hf₀eq]; linarith
      simp only [binEntropy2, div_eq_div_iff hlog2.ne' hlog2.ne'] at e1
      exact mul_right_cancel₀ hlog2.ne' e1
    have hm1 : (1 / 2 - f) ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨by linarith, by linarith⟩
    have hm2 : (1 / 2 - f₀) ∈ Set.Icc (0 : ℝ) 2⁻¹ :=
      ⟨by linarith [hf₀mem.2], by linarith [hf₀mem.1]⟩
    have := Real.binEntropy_strictMonoOn.injOn hm1 hm2 heq2
    linarith
  have hval : entropyGap delta = f₀ := by
    rw [entropyGap, if_pos ⟨h0, h1⟩, hS, csInf_singleton]
  rw [hval]
  exact ⟨hf₀mem.1, hf₀mem.2, by rw [hf₀eq]; ring⟩

/-- `H(δ) ≤ δ (1 - log δ) = δ log (e/δ)` (natural log). -/
theorem binEntropy_le_mul_one_sub_log {delta : ℝ} (hpos : 0 < delta) (h1 : delta ≤ 1 / 2) :
    Real.binEntropy delta ≤ delta * (1 - Real.log delta) := by
  have h1d : (0 : ℝ) < 1 - delta := by linarith
  have key : (1 - delta) * (-Real.log (1 - delta)) ≤ delta := by
    have hb := Real.log_le_sub_one_of_pos (inv_pos.2 h1d)
    rw [Real.log_inv] at hb
    calc (1 - delta) * (-Real.log (1 - delta))
        ≤ (1 - delta) * ((1 - delta)⁻¹ - 1) := by
          exact mul_le_mul_of_nonneg_left hb (le_of_lt h1d)
      _ = delta := by field_simp; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  nlinarith [key]

theorem entropy_gap_bounds (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2) :
    entropyGap delta ^ 2 ≤ (1 / 2) * Real.log 2 * binEntropy2 delta ∧
    entropyGap delta ≤
      (if delta = 0 then 0 else Real.sqrt ((delta / 2) * Real.log (Real.exp 1 / delta))) := by
  obtain ⟨h0, h1⟩ := hdelta
  obtain ⟨hf0, hf1, heq⟩ := entropyGap_spec h0 h1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : Real.binEntropy (1 / 2 - entropyGap delta) + Real.binEntropy delta
      = Real.log 2 := by
    have := congrArg (fun x : ℝ => x * Real.log 2) heq
    simp only [binEntropy2, add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
    linarith
  have hpin := binEntropy_le hf0 hf1
  have hhalf : (1 / 2) * Real.log 2 * binEntropy2 delta = Real.binEntropy delta / 2 := by
    simp only [binEntropy2]
    field_simp
  have ha : entropyGap delta ^ 2 ≤ (1 / 2) * Real.log 2 * binEntropy2 delta := by
    rw [hhalf]; linarith
  refine ⟨ha, ?_⟩
  by_cases hd0 : delta = 0
  · subst hd0
    rw [if_pos rfl, hhalf] at *
    simp only [Real.binEntropy_zero] at ha
    norm_num at ha
    nlinarith [hf0, ha]
  · rw [if_neg hd0]
    have hdpos : 0 < delta := lt_of_le_of_ne h0 (Ne.symm hd0)
    have hent := binEntropy_le_mul_one_sub_log hdpos h1
    have hlogdiv : Real.log (Real.exp 1 / delta) = 1 - Real.log delta := by
      rw [Real.log_div (Real.exp_ne_zero 1) hd0, Real.log_exp]
    rw [hlogdiv]
    rw [hhalf] at ha
    have hbound : entropyGap delta ^ 2 ≤ delta / 2 * (1 - Real.log delta) := by linarith
    exact (Real.le_sqrt hf0 (le_trans (sq_nonneg _) hbound)).2 hbound

/-! ### Reusable corollaries -/

/-- **Pinsker's inequality for the binary entropy**, in the symmetric form valid on all of
`[0,1]`: `h(p) ≤ log 2 - 2 (p - 1/2)^2` for the natural-log binary entropy. -/
theorem binEntropy_pinsker {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ≤ Real.log 2 - 2 * (p - 1 / 2) ^ 2 := by
  rcases le_total p (1 / 2) with hle | hgt
  · have h := binEntropy_le (u := 1 / 2 - p) (by linarith) (by linarith)
    rw [show (1 : ℝ) / 2 - (1 / 2 - p) = p by ring] at h
    calc Real.binEntropy p ≤ Real.log 2 - 2 * (1 / 2 - p) ^ 2 := h
      _ = Real.log 2 - 2 * (p - 1 / 2) ^ 2 := by ring
  · have h := binEntropy_le (u := p - 1 / 2) (by linarith) (by linarith)
    rw [show (1 : ℝ) / 2 - (p - 1 / 2) = 1 - p by ring, Real.binEntropy_one_sub] at h
    exact h

/-- The entropy gap vanishes exactly at a noiseless channel. -/
theorem entropyGap_zero : entropyGap 0 = 0 := by
  obtain ⟨hf0, -, -⟩ := entropyGap_spec (delta := 0) le_rfl (by norm_num)
  have h := (entropy_gap_bounds 0 ⟨le_rfl, by norm_num⟩).1
  simp only [binEntropy2, Real.binEntropy_zero, zero_div, mul_zero] at h
  nlinarith [hf0, h]

/-- At the maximal error rate the gap is maximal. -/
theorem entropyGap_half : entropyGap (1 / 2) = 1 / 2 := by
  obtain ⟨hf0, hf1, heq⟩ := entropyGap_spec (delta := 1 / 2) (by norm_num) le_rfl
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : binEntropy2 (1 / 2) = 1 := by
    simp only [binEntropy2, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    exact div_self hlog2.ne'
  rw [hhalf] at heq
  have hz : Real.binEntropy (1 / 2 - entropyGap (1 / 2)) = 0 := by
    have : binEntropy2 (1 / 2 - entropyGap (1 / 2)) = 0 := by linarith
    simpa only [binEntropy2, div_eq_zero_iff, hlog2.ne', or_false] using this
  rcases Real.binEntropy_eq_zero.1 hz with h | h
  · linarith
  · linarith

/-- The entropy gap is monotone in the error rate on `[0,1/2]`: this is what makes the
GLLP key-rate formula monotone in the observed bit-error rate. -/
theorem entropyGap_mono {delta delta' : ℝ} (h0 : 0 ≤ delta) (hle : delta ≤ delta')
    (h1 : delta' ≤ 1 / 2) : entropyGap delta ≤ entropyGap delta' := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hf0, hf1, heq⟩ := entropyGap_spec h0 (by linarith)
  obtain ⟨hg0, hg1, heq'⟩ := entropyGap_spec (le_trans h0 hle) h1
  -- entropy is monotone in the error rate
  have hmono : Real.binEntropy delta ≤ Real.binEntropy delta' :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩
      ⟨le_trans h0 hle, by linarith⟩ hle
  -- hence the complementary entropies compare the other way
  have hcomp : Real.binEntropy (1 / 2 - entropyGap delta')
      ≤ Real.binEntropy (1 / 2 - entropyGap delta) := by
    have e1 : Real.binEntropy (1 / 2 - entropyGap delta) + Real.binEntropy delta
        = Real.log 2 := by
      have := congrArg (fun x : ℝ => x * Real.log 2) heq
      simp only [binEntropy2, add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
      linarith
    have e2 : Real.binEntropy (1 / 2 - entropyGap delta') + Real.binEntropy delta'
        = Real.log 2 := by
      have := congrArg (fun x : ℝ => x * Real.log 2) heq'
      simp only [binEntropy2, add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
      linarith
    linarith
  have := Real.binEntropy_strictMonoOn.le_iff_le
    (a := 1 / 2 - entropyGap delta') (b := 1 / 2 - entropyGap delta)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  linarith [this.1 hcomp]

/-- Full characterization: on `[0,1/2]`, `entropyGap delta` is the *only* `f` in `[0,1/2]`
with `H(1/2 - f) + H(delta) = 1`. -/
theorem entropyGap_iff {delta : ℝ} (h0 : 0 ≤ delta) (h1 : delta ≤ 1 / 2) (f : ℝ) :
    (0 ≤ f ∧ f ≤ 1 / 2 ∧ binEntropy2 (1 / 2 - f) + binEntropy2 delta = 1)
      ↔ f = entropyGap delta := by
  obtain ⟨hg0, hg1, hgeq⟩ := entropyGap_spec h0 h1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rintro ⟨hfa, hfb, hfc⟩
    have heq2 : Real.binEntropy (1 / 2 - f) = Real.binEntropy (1 / 2 - entropyGap delta) := by
      have e1 : binEntropy2 (1 / 2 - f) = binEntropy2 (1 / 2 - entropyGap delta) := by
        linarith
      simp only [binEntropy2, div_eq_div_iff hlog2.ne' hlog2.ne'] at e1
      exact mul_right_cancel₀ hlog2.ne' e1
    have := Real.binEntropy_strictMonoOn.injOn
      (x₁ := 1 / 2 - f) (x₂ := 1 / 2 - entropyGap delta)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ heq2
    linarith
  · rintro rfl
    exact ⟨hg0, hg1, hgeq⟩

/-! ### The one-way key rate at small error rates -/

/-- `binEntropy2` is monotone on `[0,1/2]`. -/
theorem binEntropy2_monotoneOn :
    MonotoneOn binEntropy2 (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have := Real.binEntropy_strictMonoOn.monotoneOn
    (a := x) (b := y) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy
  exact div_le_div_of_nonneg_right this hlog2.le |>.trans_eq rfl

/-- The binary entropy of a ten-percent error rate is below half a bit. -/
theorem binEntropy2_one_tenth_lt_half : binEntropy2 (1 / 10) < 1 / 2 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith
  -- `log (10/9) ≤ 1/9` and `log (5/4) ≤ 1/4`, both from `log x ≤ x - 1`
  have h109 : Real.log (10 / 9) ≤ 1 / 9 := by
    have := Real.log_le_sub_one_of_pos (x := 10 / 9) (by norm_num)
    linarith
  have h54 : Real.log (5 / 4) ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (x := 5 / 4) (by norm_num)
    linarith
  -- `log 10 = 3 log 2 + log (5/4)`
  have h10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : ℝ) = 8 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have hval : Real.binEntropy (1 / 10) = (1 / 10) * Real.log 10 + (9 / 10) * Real.log (10 / 9) := by
    rw [Real.binEntropy]
    norm_num
  rw [binEntropy2, div_lt_iff₀ hlog2pos, hval, h10]
  nlinarith [h109, h54, hlog2]

/-- **One-way key rate positivity at ten percent.** For every bit-error rate up to `1/10` the
BB84/GLLP one-way rate `1 - 2 H(delta)` is strictly positive. -/
theorem oneWayRate_pos {delta : ℝ} (h0 : 0 ≤ delta) (h1 : delta ≤ 1 / 10) :
    0 < 1 - 2 * binEntropy2 delta := by
  have hmono := binEntropy2_monotoneOn (a := delta) (b := 1 / 10)
    ⟨h0, by linarith⟩ ⟨by norm_num, by norm_num⟩ h1
  have := binEntropy2_one_tenth_lt_half
  linarith

end QKDEntropyGap

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

theorem solution (delta : ℝ) (h0 : 0 ≤ delta) (h1 : delta ≤ 1 / 10) :
    0 < 1 - 2 * binEntropy2 delta :=
  QKDEntropyGap.oneWayRate_pos h0 h1

end
