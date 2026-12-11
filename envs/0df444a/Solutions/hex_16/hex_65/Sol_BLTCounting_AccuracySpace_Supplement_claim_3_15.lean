-- Prove2me | solution 1 for BLTCounting.AccuracySpace.Supplement.claim_3_15
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:58:33.723262+00:00
-- url     : https://prove2.me/submissions/e5504178-2872-467a-bd42-28a844d82fce

import Definitions.hex_47.hex_5c.Def_BLTCounting_AccuracySpace_Supplement_Lattice
import Theorems.hex_7b.hex_46.Thm_BLTCounting_AccuracySpace_claim_3_8
import Theorems.hex_b1.hex_5f.Thm_BLTCounting_AccuracySpace_corollary_3_9
import Theorems.hex_49.hex_ca.Thm_BLTCounting_AccuracySpace_equation_20
import Theorems.hex_e0.hex_9e.Thm_BLTCounting_AccuracySpace_lemma_2_7
import Theorems.hex_09.hex_ea.Thm_BLTCounting_AccuracySpace_lemma_3_7
import Theorems.hex_67.hex_05.Thm_BLTCounting_AccuracySpace_lemma_3_13

open BLTCounting.AccuracySpace BLTCounting.AccuracySpace.Supplement
open Complex Matrix MeasureTheory Filter Set
open scoped ComplexOrder Topology ComplexConjugate

private lemma c0_even (x : ℝ) : c0 (-x) = c0 x := by
  simp [c0, neg_div, Real.cosh_neg]

private lemma exp_frequency_re (t x : ℝ) : (I * (t : ℂ) * (x : ℂ)).re = 0 := by
  simp [Complex.mul_re, Complex.mul_im]

private lemma latticeH_tendsto_zero (γ : ℝ) (hγ1 : γ ≤ 1) :
    Tendsto (fun m : ℕ => latticeH m γ) atTop (𝓝 0) := by
  have hp : 0 < 1 - γ / 2 := by linarith
  have hl : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  convert (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hp).comp hl using 1
  ext m
  have hre : -(latticeL m - latticeEll m γ) = -(1 - γ / 2) * Real.log (m : ℝ) := by
    unfold latticeEll latticeL
    ring
  rw [latticeH, hre]
  simp only [latticeL, Function.comp_apply, Real.rpow_one]

private lemma hat_quadratic_decay : ∃ W : ℝ, 1 ≤ W ∧ ∀ w : ℝ, W ≤ w →
    (c0Hat w).re ≤ 8 / w ^ 2 := by
  obtain ⟨C, W, hC, _, hdecay⟩ := equation_20
  refine ⟨max 1 (max C W), le_max_left .., fun w hw => ?_⟩
  have hw1 : 1 ≤ w := (le_max_left _ _).trans hw
  have hw0 : 0 < w := by linarith
  have hCw : C ≤ w := (le_max_left C W).trans ((le_max_right 1 _).trans hw)
  have hWw : W ≤ w := (le_max_right C W).trans ((le_max_right 1 _).trans hw)
  let g : ℝ := 2 * w ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * w))
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have herr := (Complex.re_le_norm (c0Hat w - (g : ℂ))).trans (hdecay w hWw)
  change (c0Hat w - (g : ℂ)).re ≤ (C / w) * g at herr
  rw [Complex.sub_re, Complex.ofReal_re] at herr
  have hratio : C / w ≤ 1 := (div_le_iff₀ hw0).mpr (by simpa using hCw)
  have hpow : w ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hExp : Real.exp (-(Real.pi * w)) ≤ Real.exp (-w) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hg' : g ≤ 2 * Real.exp (-w) := calc
    g ≤ 2 * Real.exp (-(Real.pi * w)) := by
      dsimp [g]
      nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (Real.exp_pos (-(Real.pi * w))).le]
    _ ≤ _ := by linarith
  have hquad : w ^ 2 ≤ 2 * Real.exp w := by
    nlinarith [Real.quadratic_le_exp_of_nonneg hw0.le]
  have hexps : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (c0Hat w).re ≤ 2 * g := by
      have := mul_le_mul_of_nonneg_right hratio hg
      linarith
    _ ≤ 4 * Real.exp (-w) := by linarith
    _ ≤ 8 / w ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hw0)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hquad (Real.exp_pos (-w)).le]

private lemma band_regime (γ ε : ℝ) (hγ1 : γ ≤ 1) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ ω : ℝ, IsThreshold m γ ε ω →
      0 < latticeH m γ ∧ 0 < latticeH m γ * ω ∧ latticeH m γ * ω ≤ Real.pi := by
  obtain ⟨W, hW, hdecay⟩ := hat_quadratic_decay
  have hWp : 0 < W := by linarith
  have hsmall : ∀ᶠ m : ℕ in atTop, latticeH m γ < min (1 / 4) (1 / W) :=
    (latticeH_tendsto_zero γ hγ1).eventually_lt_const (lt_min (by norm_num) (by positivity))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hsmall
  refine ⟨max 2 M, le_max_left .., fun m hm ω hω => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_left ..) hm
  have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  let h := latticeH m γ
  have hh : 0 < h := mul_pos (Real.log_pos hmR) (Real.exp_pos _)
  have hs : h < min (1 / 4) (1 / W) := hM m (le_trans (le_max_right ..) hm)
  have hτ : 1 ≤ tauOne m γ := Real.one_le_rpow hmR.le (sub_nonneg.mpr hγ1)
  refine ⟨hh, mul_pos hh hω.1, ?_⟩
  change h * ω ≤ Real.pi
  by_contra! hlarge
  have hωinv : 1 / h < ω := by
    apply (div_lt_iff₀ hh).mpr
    linarith [Real.pi_gt_three]
  have hWinv : W < 1 / h := by
    have h' := (lt_div_iff₀ hWp).mp (hs.trans_le (min_le_right _ _))
    exact (lt_div_iff₀ hh).mpr (by simpa [mul_comm] using h')
  have hinv : 1 / ω < h := by
    apply (div_lt_iff₀ hω.1).mpr
    exact (div_lt_iff₀ hh).mp hωinv |>.trans_eq (mul_comm ω h)
  have hUpper : (c0Hat ω).re ≤ 8 / ω ^ 2 := hdecay ω (hWinv.trans hωinv).le
  have hLower : 2 * h ≤ (c0Hat ω).re := by
    rw [hω.2, Complex.ofReal_re]
    change 2 * h ≤ 2 * (1 + ε) * tauOne m γ * h
    gcongr
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hτ)]
  have hbound : 8 / ω ^ 2 < 2 * h := calc
    8 / ω ^ 2 = 8 * (1 / ω) ^ 2 := by rw [div_pow, one_pow, div_eq_mul_one_div]
    _ < 8 * h ^ 2 := by
      have hwpos := hω.1
      gcongr
    _ < 2 * h := by nlinarith [mul_pos hh (sub_pos.mpr (hs.trans_le (min_le_left _ _)))]
  exact (not_lt_of_ge (hLower.trans hUpper)) hbound

private lemma band_quadratic {K : ℕ} (θ : ℝ) (u : Fin K → ℂ) :
    star u ⬝ᵥ (bandMatrix K θ *ᵥ u) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ x in (-θ)..θ, ((‖trigPoly u x‖ ^ 2 : ℝ) : ℂ) := by
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  let E (i j : Fin K) (x : ℝ) := exp (I * (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) * x)
  let F (i j : Fin K) (x : ℝ) := conj (u i) * E i j x * u j
  have hF (i j : Fin K) : Continuous (F i j) := by
    unfold F E
    fun_prop
  have hexp (i j : Fin K) (x : ℝ) : E i j x =
      conj (exp (I * ((i : ℕ) : ℂ) * (-x : ℝ))) * exp (I * ((j : ℕ) : ℂ) * (-x : ℝ)) := by
    unfold E
    rw [← Complex.exp_conj, ← exp_add]
    congr 1
    push_cast
    simp only [map_mul, conj_I, conj_natCast, conj_ofReal, map_neg]
    ring
  have hnorm (x : ℝ) : ((‖trigPoly u (-x)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, F i j x := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    unfold trigPoly
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [F, hexp, map_mul]
    ring
  calc
    _ = c * ∑ i, ∑ j, ∫ x in (-θ)..θ, F i j x := by
      unfold dotProduct Matrix.mulVec
      simp only [Pi.star_apply, bandMatrix, Matrix.of_apply, c, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [F, E, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        Complex.star_def]
      ring
    _ = c * ∫ x in (-θ)..θ, ((‖trigPoly u (-x)‖ ^ 2 : ℝ) : ℂ) := by
      congr 1
      simp_rw [hnorm]
      rw [intervalIntegral.integral_finsetSum
        (fun i _ => (continuous_finsetSum _ fun j _ => hF i j).intervalIntegrable ..)]
      simp_rw [intervalIntegral.integral_finsetSum (fun j _ => (hF _ j).intervalIntegrable ..)]
    _ = _ := by
      congr 1
      simpa only [neg_neg] using
        (intervalIntegral.integral_comp_neg (f := fun x => ((‖trigPoly u x‖ ^ 2 : ℝ) : ℂ))
          (a := -θ) (b := θ))

private lemma sampled_domination {K : ℕ} {h θ c : ℝ} (hh : 0 < h) (hθ : 0 < θ)
    (hθπ : θ ≤ Real.pi)
    (hband : ∀ x ∈ Icc (-θ) θ, c ≤ (sampledSymbol h x).re) :
    (toeplitz K (fun t => (c0 ((t : ℝ) * h) : ℂ)) - (c : ℂ) • bandMatrix K θ).PosSemidef := by
  let a : ℤ → ℂ := fun t => (c0 ((t : ℝ) * h) : ℂ)
  have hsym (t : ℤ) : a (-t) = star (a t) := by
    simp [a, neg_mul, c0_even]
  have ha : Summable (fun t => ‖a t‖) := by
    have hz : (0 : ℝ) ∈ Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    simpa [a, mul_comm h] using (claim_3_8 h 0 hh hz).1.norm
  have hsymbol (x : ℝ) : bilateralSymbol a x = sampledSymbol h x := by
    unfold bilateralSymbol sampledSymbol
    rw [← (Equiv.neg ℤ).tsum_eq (fun t => a t * exp (I * t * x))]
    congr 1
    funext t
    simp only [Equiv.neg_apply, a, Int.cast_neg, neg_mul, mul_neg, c0_even]
    rw [mul_comm (t : ℝ) h]
  have hcontinuous : Continuous (sampledSymbol h) := by
    unfold sampledSymbol
    refine continuous_tsum (fun t => by fun_prop) ha (fun t x => ?_)
    have hr : (I * (t : ℂ) * (x : ℂ)).re = 0 := by exact_mod_cast exp_frequency_re (t : ℝ) x
    simp [a, norm_exp, Complex.neg_re, hr, mul_comm h]
  have hnonneg (x : ℝ) (hx : x ∈ Icc (-Real.pi) Real.pi) : 0 ≤ (sampledSymbol h x).re :=
    (mul_nonneg (by positivity) (lemma_3_7.1 (x / h)).2.1).trans (corollary_3_9 h x hh hx).2
  have hT : (toeplitz K a).IsHermitian := by
    ext i j
    change star (a (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))) = a (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))
    rw [← hsym, neg_sub]
  have hB := (lemma_3_13 K θ hθ hθπ).1.1.isHermitian
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hT.sub (hB.smul ?_), fun u => ?_⟩
  · simp [IsSelfAdjoint]
  change 0 ≤ star u ⬝ᵥ ((toeplitz K a - (c : ℂ) • bandMatrix K θ) *ᵥ u)
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    lemma_2_7 a ha hsym, band_quadratic]
  simp_rw [hsymbol]
  let p : ℝ → ℝ := fun x => ‖trigPoly u x‖ ^ 2
  let s : ℝ → ℝ := fun x => (sampledSymbol h x).re * p x
  have hp : Continuous p := by
    unfold p trigPoly
    fun_prop
  have hs : Continuous s := (Complex.continuous_re.comp hcontinuous).mul hp
  have heq : (∫ x in (-Real.pi)..Real.pi, sampledSymbol h x * (p x : ℂ)) =
      ∫ x in (-Real.pi)..Real.pi, (s x : ℂ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    intro x hx
    have hreal := (corollary_3_9 h x hh hx).1
    have hcast : ((sampledSymbol h x).re : ℂ) = sampledSymbol h x :=
      Complex.ext (by simp) (by simpa using hreal.symm)
    simp [s, hcast]
  change 0 ≤ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ x in (-Real.pi)..Real.pi, sampledSymbol h x * (p x : ℂ)) -
      (c : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ x in (-θ)..θ, (p x : ℂ))
  simp only [heq, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  apply Complex.zero_le_real.mpr
  have hθ' : -θ ≤ θ := by linarith
  have hm₁ : (∫ x in (-θ)..θ, c * p x) ≤ ∫ x in (-θ)..θ, s x :=
    intervalIntegral.integral_mono_on hθ'
      ((continuous_const.mul hp).intervalIntegrable ..) (hs.intervalIntegrable ..)
      fun x hx => mul_le_mul_of_nonneg_right (hband x hx) (sq_nonneg _)
  have hm₂ : (∫ x in (-θ)..θ, s x) ≤ ∫ x in (-Real.pi)..Real.pi, s x := by
    apply intervalIntegral.integral_mono_interval (neg_le_neg hθπ) hθ' hθπ
      _ (hs.intervalIntegrable ..)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (hnonneg x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hm₁
  have h := mul_le_mul_of_nonneg_left (hm₁.trans hm₂)
    (show 0 ≤ 1 / (2 * Real.pi) by positivity)
  nlinarith only [h]

theorem solution (γ ε : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ ω : ℝ, IsThreshold m γ ε ω →
        0 < latticeH m γ * ω ∧ latticeH m γ * ω ≤ Real.pi ∧
        (latticeToeplitz m γ -
          (2 * (1 + ε) * tauOne m γ : ℂ) •
            bandMatrix (latticeK m γ) (latticeH m γ * ω)).PosSemidef := by
  clear hγ hε1
  obtain ⟨m₀, hm₀, hreg⟩ := band_regime γ ε hγ1 hε
  refine ⟨m₀, hm₀, fun m hm ω hω => ?_⟩
  obtain ⟨hh, hθ, hθπ⟩ := hreg m hm ω hω
  let h := latticeH m γ
  let c : ℝ := 2 * (1 + ε) * tauOne m γ
  refine ⟨hθ, hθπ, ?_⟩
  have hc : (c : ℂ) = 2 * (1 + (ε : ℂ)) * (tauOne m γ : ℂ) := by
    simp [c]
  rw [← hc]
  change (toeplitz _ (fun t => (c0 ((t : ℝ) * h) : ℂ)) -
    (c : ℂ) • bandMatrix _ (h * ω)).PosSemidef
  apply sampled_domination hh hθ hθπ
  intro x hx
  have hxπ : x ∈ Icc (-Real.pi) Real.pi := ⟨(neg_le_neg hθπ).trans hx.1, hx.2.trans hθπ⟩
  have habs : |x / h| ≤ ω := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, mul_comm]
    exact abs_le.mpr hx
  have hhat : (c0Hat ω).re ≤ (c0Hat (x / h)).re := by
    have hmono := lemma_3_7.2.antitoneOn (mem_Ici.mpr (abs_nonneg (x / h)))
      (mem_Ici.mpr hω.1.le) habs
    by_cases hx0 : 0 ≤ x / h
    · rwa [abs_of_nonneg hx0] at hmono
    · rwa [abs_of_neg (lt_of_not_ge hx0), (lemma_3_7.1 (x / h)).2.2] at hmono
  have hthreshold : (c0Hat ω).re = c * h := congrArg Complex.re hω.2
  have hscaled := mul_le_mul_of_nonneg_left hhat (by positivity : 0 ≤ 1 / h)
  rw [hthreshold, one_div, ← mul_assoc, mul_comm h⁻¹ c, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one]
    at hscaled
  exact (by simpa only [one_div] using (corollary_3_9 h x hh hxπ).2 :
    h⁻¹ * (c0Hat (x / h)).re ≤ (sampledSymbol h x).re) |> hscaled.trans
