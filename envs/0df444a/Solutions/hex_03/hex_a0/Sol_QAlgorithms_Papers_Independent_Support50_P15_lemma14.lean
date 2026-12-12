-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P15.lemma14
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:43:39.310705+00:00
-- url     : https://prove2.me/submissions/7b63f675-268e-4477-96f9-373779234eb9

import Definitions.hex_4c.hex_67.Def_QAlgorithms_Papers_Independent_Support50_P15

noncomputable section

open QAlgorithms.Papers.Independent.Support50.P15
open Set

private def entropySlope (d : ℕ) (x : ℝ) : ℝ :=
  Real.log (1 - x) - Real.log x + Real.log ((d : ℝ) - 1)

private lemma entropySlope_eq_log (d : ℕ) (hd : (1 : ℝ) < d) {x : ℝ}
    (hx : 0 < x) (hx₁ : x < 1) :
    entropySlope d x = Real.log ((1 - x) / x * ((d : ℝ) - 1)) := by
  rw [Real.log_mul (div_ne_zero (sub_ne_zero.mpr (ne_of_gt hx₁)) hx.ne')
    (sub_ne_zero.mpr hd.ne'), Real.log_div (sub_ne_zero.mpr (ne_of_gt hx₁)) hx.ne']
  rfl

private lemma variance_bddAbove (d : ℕ) (hd : (2 : ℝ) ≤ d) :
    BddAbove (varianceObjective d '' Ioo 0 (1 / 2)) := by
  refine ⟨4 * ((d : ℝ) - 1), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hx₀, hx₂⟩ := hx
  have hx₁ : 0 < 1 - x := by linarith
  let z : ℝ := (1 - x) / x * ((d : ℝ) - 1)
  have hz₁ : 1 ≤ z := by
    change 1 ≤ (1 - x) / x * ((d : ℝ) - 1)
    calc
      1 ≤ (1 - x) / x := (le_div_iff₀ hx₀).mpr (by linarith)
      _ ≤ (1 - x) / x * ((d : ℝ) - 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hlog : Real.log z ≤ 2 * √z := by
    have hz : 0 < z := by linarith
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hz)
    rw [Real.log_sqrt hz.le] at h
    linarith
  have hsquare : (Real.log z) ^ 2 ≤ 4 * z := by
    calc
      (Real.log z) ^ 2 ≤ (2 * √z) ^ 2 :=
        (sq_le_sq₀ (Real.log_nonneg hz₁) (by positivity)).2 hlog
      _ = 4 * z := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  change x * (1 - x) * (Real.log z) ^ 2 ≤ 4 * ((d : ℝ) - 1)
  calc
    _ ≤ x * (1 - x) * (4 * z) := mul_le_mul_of_nonneg_left hsquare (by positivity)
    _ = 4 * ((d : ℝ) - 1) * (1 - x) ^ 2 := by
      dsimp [z]
      field_simp
    _ ≤ 4 * ((d : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left
        (by simpa using (sq_le_sq₀ hx₁.le zero_le_one).2 (by linarith)) (by linarith)
    _ = 4 * ((d : ℝ) - 1) := mul_one _

private lemma maxVariance_pos (d : ℕ) (hd : (2 : ℝ) ≤ d) : 0 < maxVariance d := by
  have hz : 1 < (1 - (1 / 4 : ℝ)) / (1 / 4) * ((d : ℝ) - 1) := by norm_num; linarith
  have h : 0 < varianceObjective d (1 / 4) := by
    unfold varianceObjective
    exact mul_pos (by norm_num) (pow_pos (Real.log_pos hz) _)
  exact h.trans_le (le_csSup (variance_bddAbove d hd)
    ⟨1 / 4, by norm_num, rfl⟩)

private lemma massLimit_lt_one (d : ℕ) (hd : (2 : ℝ) ≤ d) : massLimit d < 1 := by
  unfold massLimit
  exact (div_lt_iff₀ (show (0 : ℝ) < d by linarith)).2 (by linarith)

-- Eq. (7) takes the supremum over the open half interval. For larger admissible
-- masses, reflecting the mass about 1/2 can only increase the objective.
private lemma variance_le_maxVariance (d : ℕ) (hd : (2 : ℝ) ≤ d) {x : ℝ}
    (hx : 0 < x) (hxm : x ≤ massLimit d) : varianceObjective d x ≤ maxVariance d := by
  have hx₁ : x < 1 := hxm.trans_lt (massLimit_lt_one d hd)
  have hbound : ∀ y ∈ Ioo (0 : ℝ) (1 / 2), varianceObjective d y ≤ maxVariance d :=
    fun y hy => le_csSup (variance_bddAbove d hd) ⟨y, hy, rfl⟩
  rcases lt_trichotomy x (1 / 2) with h | rfl | h
  · exact hbound x ⟨hx, h⟩
  · have ha : 0 < (d : ℝ) - 1 := by linarith
    have hc : ContinuousAt (varianceObjective d) (1 / 2) := by
      unfold varianceObjective
      fun_prop (disch := positivity)
    have hm : (1 / 2 : ℝ) ∈ closure (Ioo 0 (1 / 2)) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
      exact ⟨by norm_num, le_rfl⟩
    exact ContinuousWithinAt.closure_le hm hc.continuousWithinAt continuousWithinAt_const hbound
  · have hratio : 1 ≤ (1 - x) / x * ((d : ℝ) - 1) := by
      have hxd := (le_div_iff₀ (show (0 : ℝ) < d by linarith)).1 hxm
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hx).2 (by nlinarith)
    have hratio' : (1 - x) / x * ((d : ℝ) - 1) ≤
        (1 - (1 - x)) / (1 - x) * ((d : ℝ) - 1) := by
      have hx₁' : 0 < 1 - x := by linarith
      rw [sub_sub_cancel]
      exact mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hx hx₁').2 (by nlinarith))
        (by linarith)
    have hsquare := (sq_le_sq₀ (Real.log_nonneg hratio)
      (Real.log_nonneg (hratio.trans hratio'))).2
      (Real.log_le_log (by linarith [hratio]) hratio')
    refine le_trans ?_ (hbound (1 - x) ⟨by linarith, by linarith⟩)
    unfold varianceObjective
    rw [show (1 - x) * (1 - (1 - x)) = x * (1 - x) by ring]
    exact mul_le_mul_of_nonneg_left hsquare (by positivity)

private lemma hasDerivAt_spectrumEntropy (d : ℕ) {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (degenerateSpectrumEntropy d) (entropySlope d x) x := by
  have h := (Real.hasDerivAt_binEntropy hx.ne' hx₁.ne).add
    ((hasDerivAt_id x).mul_const (Real.log ((d : ℝ) - 1)))
  change HasDerivAt (degenerateSpectrumEntropy d)
    (Real.log (1 - x) - Real.log x + 1 * Real.log ((d : ℝ) - 1)) x at h
  rwa [one_mul] at h

private lemma hasDerivAt_entropySlope (d : ℕ) {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (entropySlope d) (-1 / (x * (1 - x))) x := by
  have hcomp := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log
    (sub_ne_zero.mpr (ne_of_gt hx₁))
  have h := (hcomp.sub (Real.hasDerivAt_log hx.ne')).add_const (Real.log ((d : ℝ) - 1))
  change HasDerivAt (entropySlope d) ((0 - 1) / (1 - x) - x⁻¹) x at h
  convert h using 1
  field_simp [hx.ne', sub_ne_zero.mpr (ne_of_gt hx₁)]
  ring

private lemma klTerm_coe {p q : ℝ} (hq : q ≠ 0) :
    klTerm p q = ((p * Real.log p - p * Real.log q : ℝ) : EReal) := by
  by_cases hp : p = 0
  · simp [klTerm, hp]
  · rw [klTerm, if_neg hp, if_neg hq, Real.log_div hp hq, mul_sub]

private lemma binaryRelative_eq_coe (d : ℕ) (s : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    binaryRelative s r =
      (((s - r) * entropySlope d r -
        (degenerateSpectrumEntropy d s - degenerateSpectrumEntropy d r) : ℝ) : EReal) := by
  rw [binaryRelative, klTerm_coe hr.ne', klTerm_coe (sub_ne_zero.mpr (ne_of_gt hr₁)),
    ← EReal.coe_add]
  congr 1
  simp only [entropySlope, degenerateSpectrumEntropy, Real.binEntropy, Real.log_inv]
  ring

-- The difference G in Eq. (82), after canceling the linear entropy difference.
private lemma residual_nonneg (d : ℕ) (hd : (2 : ℝ) ≤ d) {s r : ℝ}
    (hs : s ∈ Icc 0 (massLimit d)) (hr : r ∈ Icc 0 (massLimit d)) (hr₀ : 0 < r) :
    0 ≤ (s - r) * entropySlope d r - maxVariance d *
        (Real.exp ((degenerateSpectrumEntropy d s - degenerateSpectrumEntropy d r) /
          maxVariance d) - 1) := by
  let N := maxVariance d
  have hN : 0 < N := maxVariance_pos d hd
  let H := degenerateSpectrumEntropy d
  let L := entropySlope d
  let E : ℝ → ℝ := fun x => Real.exp ((H x - H r) / N)
  let G : ℝ → ℝ := fun x => (x - r) * L r - N * (E x - 1)
  let G' : ℝ → ℝ := fun x => L r - E x * L x
  have hE (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
      HasDerivAt E (E x * (L x / N)) x :=
    (((hasDerivAt_spectrumEntropy d hx hx₁).sub_const (H r)).div_const N).exp
  have hG (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) : HasDerivAt G (G' x) x := by
    have h := (((hasDerivAt_id x).sub_const r).mul_const (L r)).sub
      (((hE x hx hx₁).sub_const 1).const_mul N)
    change HasDerivAt G (1 * L r - N * (E x * (L x / N))) x at h
    convert h using 1
    dsimp [G']
    field_simp [hN.ne']
  have hG' (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
      HasDerivAt G' (E x / (N * (x * (1 - x))) * (N - x * (1 - x) * (L x) ^ 2)) x := by
    have h := (hasDerivAt_const x (L r)).sub
      ((hE x hx hx₁).mul (hasDerivAt_entropySlope d hx hx₁))
    change HasDerivAt G' (0 - (E x * (L x / N) * L x + E x * (-1 / (x * (1 - x))))) x at h
    convert h using 1
    field_simp [hN.ne', hx.ne', sub_ne_zero.mpr (ne_of_gt hx₁)]
    ring
  have hGcont : Continuous G := by
    unfold G E H degenerateSpectrumEntropy
    fun_prop
  have hconv : ConvexOn ℝ (Icc 0 (massLimit d)) G := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..) hGcont.continuousOn
      (f' := G') (f'' := fun x =>
        E x / (N * (x * (1 - x))) * (N - x * (1 - x) * (L x) ^ 2))
    all_goals
      intro x hx
      rw [interior_Icc] at hx
      have hx₀ := hx.1
      have hx₁ := hx.2.trans (massLimit_lt_one d hd)
    · exact (hG x hx₀ hx₁).hasDerivWithinAt
    · exact (hG' x hx₀ hx₁).hasDerivWithinAt
    · have hvar := variance_le_maxVariance d hd hx₀ hx.2.le
      have hlog := entropySlope_eq_log d (by linarith : (1 : ℝ) < d) hx₀ hx₁
      exact mul_nonneg (by unfold E; positivity) (by
        change 0 ≤ N - x * (1 - x) * (entropySlope d x) ^ 2
        rw [hlog, sub_nonneg]
        exact hvar)
  have hzero : G r = 0 := by simp [G, E]
  have hstationary : HasDerivAt G 0 r := by
    simpa [G', E] using hG r hr₀ (hr.2.trans_lt (massLimit_lt_one d hd))
  change 0 ≤ G s
  rcases lt_trichotomy s r with h | rfl | h
  · have hslope := hconv.slope_le_of_hasDerivAt hs hr h hstationary
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h), zero_mul, hzero] at hslope
    linarith
  · rw [hzero]
  · have hslope := hconv.le_slope_of_hasDerivAt hr hs h hstationary
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h), zero_mul, hzero] at hslope
    linarith

theorem solution {d : ℕ} (hd : 2 ≤ d) (delta : ℝ)
    (_hdelta : delta ∈ Icc (-Real.log d) (Real.log d)) :
    (exponentialBound (maxVariance d) delta : EReal) ≤ tightBound d delta := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine le_sInf ?_
  rintro _ ⟨s, r, ⟨hs, hr, hdiff⟩, rfl⟩
  rcases hr.1.eq_or_lt with hr₀ | hr₀
  · subst r
    by_cases hz : s = 0
    · subst s
      simp at hdiff
      simp [← hdiff, exponentialBound, binaryRelative, klTerm]
    · have h : binaryRelative s 0 = ⊤ := by
        unfold binaryRelative
        rw [show klTerm s 0 = ⊤ by simp [klTerm, hz]]
        rw [sub_zero, klTerm_coe one_ne_zero, EReal.top_add_coe]
      rw [h]
      exact le_top
  · rw [binaryRelative_eq_coe d s hr₀ (hr.2.trans_lt (massLimit_lt_one d hd')),
      hdiff, EReal.coe_le_coe_iff]
    have hG := residual_nonneg d hd' hs hr hr₀
    rw [hdiff] at hG
    unfold exponentialBound
    have hN : maxVariance d ≠ 0 := (maxVariance_pos d hd').ne'
    rw [mul_sub, mul_div_cancel₀ _ hN]
    linarith
