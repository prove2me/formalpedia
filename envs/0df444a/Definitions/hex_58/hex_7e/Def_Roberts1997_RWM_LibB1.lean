-- Prove2me | Definitions.hex_58.hex_7e.Def_Roberts1997_RWM_LibB1
-- name    : Roberts1997_RWM_LibB1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:03:14.450048+00:00
-- url     : https://prove2.me/theorems/587e899f-c47f-5023-b1a7-980083e0c3d3
-- title:
--   Library: calculus of log f and the law of large numbers under pi_n
-- statement:
--   Library of proved calculus facts about $L=\log f$ and the law of large numbers under $\pi_n$, for the proof of Theorem 1.1 of Roberts–Gelman–Gilks (1997).
--
--   1. $L$ is $C^2$, $L'=f'/f$ is Lipschitz with constant $K$, and $|L''|\le K$; first- and second-order Taylor bounds $|L(y+h)-L(y)-L'(y)h|\le Kh^2$ and $|L(y+h)-L(y)-L'(y)h-\tfrac12L''(y)h^2|\le Kh^2$.
--   2. $I=\mathbb E_f[(f'/f)^2]>0$ and $\mathbb E_f[-L'']=I$.
--   3. **Law of large numbers.** For every $\eta>0$,
--   $$\pi_n\bigl(|R_n-I|>\eta\ \text{or}\ |S_n-I|>\eta\ \text{or}\ \rho_n>\eta\bigr)\to0,$$
--   where $R_n,S_n$ are the empirical averages of $(L')^2$ and $-L''$ over coordinates $2,\dots,n$ (p. 114) and $\rho_n$ is the summed expected second-order Taylor remainder of $L$ for a proposal step $\sigma_nZ$.
--
--   Item 3 is the single-time content of Lemma 2.1 used in our proof. The moment condition (A2) is not needed. **Formalization Note** Helpers are in `Roberts1997.RWM.B1`.
-- source:
--   Roberts, Gelman, Gilks (1997), Ann. Appl. Probab. 7(1) 110-120, https://doi.org/10.1214/aoap/1034625254, Section 2 (proof of Theorem 1.1); Ethier-Kurtz (1986) Ch. 7 Thm 4.1

import Definitions.hex_9c.hex_ca.Def_Roberts1997_RWM_Characteristics



namespace Roberts1997.RWM.B1

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

theorem B1_contDiff1_deriv (hf : IsRegularTarget f) : ContDiff ℝ 1 (deriv f) :=
  ContDiff.deriv' hf.contDiff

theorem B1_differentiable (hf : IsRegularTarget f) : Differentiable ℝ f :=
  hf.contDiff.differentiable (by norm_num)

theorem B1_differentiable_deriv (hf : IsRegularTarget f) : Differentiable ℝ (deriv f) :=
  (B1_contDiff1_deriv hf).differentiable (by norm_num)

theorem B1_f_continuous (hf : IsRegularTarget f) : Continuous f := hf.contDiff.continuous

theorem B1_deriv_continuous (hf : IsRegularTarget f) : Continuous (deriv f) :=
  (B1_contDiff1_deriv hf).continuous

theorem B1_deriv2_continuous (hf : IsRegularTarget f) : Continuous (deriv (deriv f)) :=
  (B1_contDiff1_deriv hf).continuous_deriv le_rfl

theorem B1_logD_contDiff (hf : IsRegularTarget f) : ContDiff ℝ 1 (logD f) := by
  have : logD f = deriv f / f := rfl
  rw [this]
  exact (B1_contDiff1_deriv hf).div (hf.contDiff.of_le (by norm_num)) (fun x => (hf.pos x).ne')

theorem B1_hasDerivAt_logf (hf : IsRegularTarget f) (y : ℝ) :
    HasDerivAt (fun z => Real.log (f z)) (logD f y) y :=
  ((B1_differentiable hf) y).hasDerivAt.log (hf.pos y).ne'

theorem B1_hasDerivAt_logD (hf : IsRegularTarget f) (y : ℝ) :
    HasDerivAt (logD f) (logD2 f y) y :=
  ((B1_logD_contDiff hf).differentiable (by norm_num) y).hasDerivAt

theorem B1_logD2_eq (hf : IsRegularTarget f) (y : ℝ) :
    logD2 f y = (deriv (deriv f) y * f y - deriv f y * deriv f y) / f y ^ 2 := by
  have h1 : HasDerivAt (deriv f) (deriv (deriv f) y) y :=
    ((B1_differentiable_deriv hf) y).hasDerivAt
  have h2 : HasDerivAt f (deriv f y) y := ((B1_differentiable hf) y).hasDerivAt
  have := h1.div h2 (hf.pos y).ne'
  exact this.deriv

theorem B1_logD_lip (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ y z, |logD f y - logD f z| ≤ K * |y - z|) ∧ ∀ y, |logD2 f y| ≤ K := by
  obtain ⟨K, hK⟩ := hf.lipschitz_logDeriv
  have hK' : LipschitzWith K (logD f) := hK
  refine ⟨K, K.2, fun y z => ?_, fun y => ?_⟩
  · have := hK'.dist_le_mul y z
    simpa [Real.dist_eq] using this
  · have := norm_deriv_le_of_lipschitz (x₀ := y) hK'
    simpa [logD2] using this

theorem B1_mvt {g g' : ℝ → ℝ} (h : ℝ) (C : ℝ)
    (hd : ∀ t, HasDerivAt g (g' t) t) (hb : ∀ t ∈ uIcc 0 h, |g' t| ≤ C) :
    |g h - g 0| ≤ C * |h| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := uIcc 0 h) (x := 0) (y := h) (C := C) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by simpa using hb t ht) (convex_uIcc 0 h) (by simp) (by simp)
  simpa using this

theorem B1_abs_le_of_mem_uIcc {t h : ℝ} (ht : t ∈ uIcc 0 h) : |t| ≤ |h| := by
  rcases le_total 0 h with h0 | h0
  · rw [uIcc_of_le h0] at ht
    rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
  · rw [uIcc_of_ge h0] at ht
    rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]

theorem B1_taylor1 (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y h : ℝ,
      |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K * h ^ 2 := by
  obtain ⟨K, hK0, hK, -⟩ := B1_logD_lip hf
  refine ⟨K, hK0, fun y h => ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => Real.log (f (y + t)) - Real.log (f y) - logD f y * t)
      (logD f (y + t) - logD f y) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.log (f (y + t))) (logD f (y + t)) t := by
      exact (B1_hasDerivAt_logf hf (y + t)).comp_const_add y t
    have h2 : HasDerivAt (fun t => logD f y * t) (logD f y) t := by
      simpa using (hasDerivAt_id t).const_mul (logD f y)
    exact (h1.sub_const (Real.log (f y))).sub h2
  have := B1_mvt (g := fun t => Real.log (f (y + t)) - Real.log (f y) - logD f y * t) h (K * |h|)
    hd (fun t ht => by
      have := hK (y + t) y
      rw [show y + t - y = t by ring] at this
      exact this.trans (mul_le_mul_of_nonneg_left (B1_abs_le_of_mem_uIcc ht) hK0))
  simp only [add_zero, sub_self, mul_zero, sub_zero] at this
  calc _ ≤ K * |h| * |h| := this
    _ = K * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem B1_rem2_hasDeriv (hf : IsRegularTarget f) (y t : ℝ) :
    HasDerivAt (fun t => Real.log (f (y + t)) - Real.log (f y) - logD f y * t
      - logD2 f y * t ^ 2 / 2) (logD f (y + t) - logD f y - logD2 f y * t) t := by
  have h1 : HasDerivAt (fun t => Real.log (f (y + t))) (logD f (y + t)) t := by
    exact (B1_hasDerivAt_logf hf (y + t)).comp_const_add y t
  have h2 : HasDerivAt (fun t => logD f y * t) (logD f y) t := by
    simpa using (hasDerivAt_id t).const_mul (logD f y)
  have h3 : HasDerivAt (fun t => logD2 f y * t ^ 2 / 2) (logD2 f y * t) t := by
    exact (((hasDerivAt_pow 2 t).const_mul (logD2 f y)).div_const 2).congr_deriv
      (by ring)
  exact ((h1.sub_const (Real.log (f y))).sub h2).sub h3

theorem B1_logD_rem (hf : IsRegularTarget f) (y t C : ℝ)
    (hC : ∀ u ∈ uIcc 0 t, |logD2 f (y + u) - logD2 f y| ≤ C) :
    |logD f (y + t) - logD f y - logD2 f y * t| ≤ C * |t| := by
  have hd : ∀ u, HasDerivAt (fun u => logD f (y + u) - logD2 f y * u)
      (logD2 f (y + u) - logD2 f y) u := by
    intro u
    have h1 : HasDerivAt (fun u => logD f (y + u)) (logD2 f (y + u)) u := by
      exact (B1_hasDerivAt_logD hf (y + u)).comp_const_add y u
    have h2 : HasDerivAt (fun u => logD2 f y * u) (logD2 f y) u := by
      simpa using (hasDerivAt_id u).const_mul (logD2 f y)
    exact h1.sub h2
  have := B1_mvt (g := fun u => logD f (y + u) - logD2 f y * u) t C hd hC
  simp only [add_zero, mul_zero, sub_zero] at this
  convert this using 2; ring

theorem B1_taylor2 (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y h : ℝ,
      |Real.log (f (y + h)) - Real.log (f y) - logD f y * h - logD2 f y * h ^ 2 / 2|
        ≤ K * h ^ 2 := by
  obtain ⟨K, hK0, -, hK2⟩ := B1_logD_lip hf
  refine ⟨2 * K, by positivity, fun y h => ?_⟩
  have := B1_mvt h (2 * K * |h|) (B1_rem2_hasDeriv hf y) (fun t ht => by
    have := B1_logD_rem hf y t (2 * K) (fun u _ => by
      calc _ ≤ |logD2 f (y + u)| + |logD2 f y| := abs_sub _ _
        _ ≤ K + K := add_le_add (hK2 _) (hK2 _)
        _ = 2 * K := by ring)
    exact this.trans (mul_le_mul_of_nonneg_left (B1_abs_le_of_mem_uIcc ht) (by positivity)))
  simp only [add_zero, sub_self, mul_zero, zero_div, sub_zero, ne_eq] at this
  calc _ ≤ 2 * K * |h| * |h| := by simpa using this
    _ = 2 * K * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem B1_taylor2_small (hf : IsRegularTarget f) (y ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      |Real.log (f (y + h)) - Real.log (f y) - logD f y * h - logD2 f y * h ^ 2 / 2|
        ≤ ε * h ^ 2 := by
  have hc : Continuous fun u => logD2 f (y + u) := by
    have : Continuous (logD2 f) := by
      have : logD2 f = deriv (logD f) := rfl
      rw [this]; exact (B1_logD_contDiff hf).continuous_deriv le_rfl
    fun_prop
  have := Metric.continuous_iff.1 hc 0 ε hε
  obtain ⟨δ, hδ, hδ'⟩ := this
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have := B1_mvt h (ε * |h|) (B1_rem2_hasDeriv hf y) (fun t ht => by
    have := B1_logD_rem hf y t ε (fun u hu => by
      have hu' : |u| < δ := lt_of_le_of_lt ((B1_abs_le_of_mem_uIcc hu).trans
        (B1_abs_le_of_mem_uIcc ht)) hh
      have := hδ' u (by simpa [Real.dist_eq] using hu')
      simpa [Real.dist_eq] using this.le)
    exact this.trans (mul_le_mul_of_nonneg_left (B1_abs_le_of_mem_uIcc ht) hε.le))
  simp only [add_zero, sub_self, mul_zero, zero_div, sub_zero] at this
  calc _ ≤ ε * |h| * |h| := by simpa using this
    _ = ε * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

end Roberts1997.RWM.B1



namespace Roberts1997.RWM.B1

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem B1_rest_eq (n : ℕ) (hn : 1 ≤ n) : rest n = Finset.univ.erase ⟨0, hn⟩ := by
  ext i; simp [rest, Fin.ext_iff]

theorem B1_card_rest (n : ℕ) (hn : 1 ≤ n) : ((rest n).card : ℝ) = n - 1 := by
  rw [B1_rest_eq n hn, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]

theorem B1_integral_pi_eval {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ) (i : Fin n)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (x i) ∂(Measure.pi fun _ : Fin n => ν) = ∫ y, g y ∂ν := by
  have hev : Measure.map (fun ω : Fin n → ℝ => ω i) (Measure.pi fun _ : Fin n => ν) = ν :=
    (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  rw [← integral_map (measurable_pi_apply i).aemeasurable (by rw [hev]; exact hg), hev]

theorem B1_pi_cheb {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : MemLp g 2 ν)
    {m : ℝ} (hm : ∫ y, g y ∂ν = m) {η : ℝ} (hη : 0 < η) (n : ℕ) (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n => ν) {x | η < |(∑ i ∈ rest n, g (x i)) / ((n : ℝ) - 1) - m|}
      ≤ ENNReal.ofReal (Var[g; ν] / (((n : ℝ) - 1) * η ^ 2)) := by
  set π := Measure.pi fun _ : Fin n => ν
  set X : Fin n → ℝ → ℝ := fun i => if i.val ≠ 0 then g else 0 with hXdef
  have hX : ∀ i, MemLp (X i) 2 ν := by
    intro i; simp only [hXdef]; split_ifs
    · exact hg
    · exact MemLp.zero
  set S : (Fin n → ℝ) → ℝ := ∑ i, fun ω => X i (ω i) with hSdef
  have hS : ∀ ω, S ω = ∑ i ∈ rest n, g (ω i) := by
    intro ω
    simp only [hSdef, Finset.sum_apply, rest, Finset.sum_filter, hXdef]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hcard := B1_card_rest n (by omega)
  have hvar : Var[S; π] = ((n : ℝ) - 1) * Var[g; ν] := by
    rw [hSdef, variance_sum_pi hX, ← hcard]
    have hh : ∑ i, Var[X i; ν] = ∑ i ∈ rest n, Var[g; ν] := by
      simp only [rest, Finset.sum_filter, hXdef]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [variance_zero]
    rw [hh, Finset.sum_const, nsmul_eq_mul]
  have hSmem : MemLp S 2 π := by
    rw [hSdef]
    exact memLp_finset_sum' _ fun i _ =>
      (hX i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν) i)
  have hmean : π[S] = ((n : ℝ) - 1) * m := by
    have : S = fun ω => ∑ i ∈ rest n, g (ω i) := funext hS
    rw [this, integral_finset_sum]
    · rw [Finset.sum_congr rfl fun i _ => B1_integral_pi_eval n i hg.aestronglyMeasurable,
        Finset.sum_const, hm, ← hcard, nsmul_eq_mul]
    · intro i _
      exact (measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable
        (hg.integrable one_le_two)
  have hc : 0 < ((n : ℝ) - 1) * η := by nlinarith
  have hcheb := meas_ge_le_variance_div_sq hSmem hc
  refine le_trans (measure_mono ?_) (hcheb.trans_eq ?_)
  · intro x hx
    simp only [Set.mem_setOf] at hx ⊢
    rw [hmean, hS]
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have : (∑ i ∈ rest n, g (x i)) / ((n : ℝ) - 1) - m
        = ((∑ i ∈ rest n, g (x i)) - ((n : ℝ) - 1) * m) / ((n : ℝ) - 1) := by
      field_simp
    rw [this, abs_div, abs_of_pos hpos, lt_div_iff₀ hpos] at hx
    linarith
  · rw [hvar]; congr 1
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    field_simp

theorem B1_tendsto_inv (V η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (V / (((n : ℝ) - 1) * η ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - 1) * η ^ 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop |>.congr
      (fun n => by ring)).atTop_mul_const (by positivity)
  have h2 : Tendsto (fun n : ℕ => V / (((n : ℝ) - 1) * η ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  simpa using (ENNReal.tendsto_ofReal h2)

theorem B1_pi_lln {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : MemLp g 2 ν)
    {m : ℝ} (hm : ∫ y, g y ∂ν = m) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν)
      {x | η < |(∑ i ∈ rest n, g (x i)) / ((n : ℝ) - 1) - m|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (B1_tendsto_inv (Var[g; ν]) η hη) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact B1_pi_cheb hg hm hη n hn

end Roberts1997.RWM.B1



namespace Roberts1997.RWM.B1

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

theorem B1_f_integrable (hf : IsRegularTarget f) : Integrable f := by
  by_contra h
  have := hf.integral_eq_one
  rw [integral_undef h] at this
  norm_num at this

theorem B1_fLaw_eq (f : ℝ → ℝ) :
    fLaw f = volume.withDensity (fun y => ((f y).toNNReal : ℝ≥0∞)) := rfl

theorem B1_fLaw_prob (hf : IsRegularTarget f) : IsProbabilityMeasure (fLaw f) := by
  constructor
  rw [fLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (B1_f_integrable hf)
      (ae_of_all _ fun x => (hf.pos x).le), hf.integral_eq_one, ENNReal.ofReal_one]

theorem B1_fmeas (hf : IsRegularTarget f) : Measurable fun y => (f y).toNNReal :=
  (B1_f_continuous hf).measurable.real_toNNReal

theorem B1_integral_fLaw (hf : IsRegularTarget f) (g : ℝ → ℝ) :
    ∫ y, g y ∂(fLaw f) = ∫ y, f y * g y := by
  rw [B1_fLaw_eq, integral_withDensity_eq_integral_smul (B1_fmeas hf)]
  congr 1; funext y
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf.pos y).le]

theorem B1_integrable_fLaw (hf : IsRegularTarget f) {g : ℝ → ℝ} :
    Integrable g (fLaw f) ↔ Integrable (fun y => f y * g y) := by
  rw [B1_fLaw_eq, integrable_withDensity_iff_integrable_smul (B1_fmeas hf)]
  apply integrable_congr
  exact ae_of_all _ fun y => by
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf.pos y).le]

theorem B1_logD_pow_int (hf : IsRegularTarget f) (k : ℕ) (hk : k ≤ 8) :
    Integrable (fun y => f y * |logD f y| ^ k) := by
  refine Integrable.mono' ((B1_f_integrable hf).add hf.A1) ?_ (ae_of_all _ fun y => ?_)
  · exact ((B1_f_continuous hf).mul ((B1_logD_contDiff hf).continuous.abs.pow k)).aestronglyMeasurable
  · have hfy := hf.pos y
    have ha : |logD f y| ^ k ≤ 1 + (logD f y) ^ 8 := by
      rcases le_or_gt (|logD f y|) 1 with h | h
      · have : |logD f y| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) h
        nlinarith [pow_two_nonneg ((logD f y) ^ 4)]
      · have h1 : |logD f y| ^ k ≤ |logD f y| ^ 8 := pow_le_pow_right₀ h.le hk
        have : |logD f y| ^ 8 = (logD f y) ^ 8 := by
          rw [show (8:ℕ) = 2 * 4 from rfl, pow_mul, pow_mul, sq_abs]
        linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    show f y * |logD f y| ^ k ≤ f y + (deriv f y / f y) ^ 8 * f y
    have : (deriv f y / f y) = logD f y := rfl
    rw [this]; nlinarith

theorem B1_logD_sq_int (hf : IsRegularTarget f) : Integrable (fun y => logD f y ^ 2 * f y) := by
  refine (B1_logD_pow_int hf 2 (by norm_num)).congr (ae_of_all _ fun y => ?_)
  simp only [sq_abs]; ring

theorem B1_deriv_int (hf : IsRegularTarget f) : Integrable (deriv f) := by
  refine (B1_logD_pow_int hf 1 (by norm_num)).mono' (B1_deriv_continuous hf).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hfy := hf.pos y
  have : deriv f y = f y * logD f y := by unfold logD; field_simp
  rw [Real.norm_eq_abs, this, abs_mul, abs_of_pos hfy, pow_one]

theorem B1_logD2_mul_f (hf : IsRegularTarget f) (y : ℝ) :
    f y * logD2 f y = deriv (deriv f) y - logD f y ^ 2 * f y := by
  rw [B1_logD2_eq hf]; unfold logD
  have := hf.pos y
  field_simp

theorem B1_int_logD2 (hf : IsRegularTarget f) : ∫ y, f y * logD2 f y = -fisherI f := by
  obtain ⟨K, hK0, -, hK2⟩ := B1_logD_lip hf
  have hc2 : Continuous (logD2 f) := (B1_logD_contDiff hf).continuous_deriv le_rfl
  have hint1 : Integrable (fun y => f y * logD2 f y) := by
    refine Integrable.mono' ((B1_f_integrable hf).const_mul K)
      ((B1_f_continuous hf).mul hc2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf.pos y), mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK2 y) (hf.pos y).le
  have h2 : Integrable (deriv (deriv f)) := by
    refine (hint1.add (B1_logD_sq_int hf)).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply, B1_logD2_mul_f hf]; ring
  have h0 : ∫ y, deriv (deriv f) y = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => ((B1_differentiable_deriv hf) x).hasDerivAt) h2 (B1_deriv_int hf)
  simp_rw [B1_logD2_mul_f hf]
  rw [integral_sub h2 (B1_logD_sq_int hf), h0]
  simp [fisherI, logD]

end Roberts1997.RWM.B1



namespace Roberts1997.RWM.B1

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

noncomputable def B1_rem (f : ℝ → ℝ) (y h : ℝ) : ℝ :=
  Real.log (f (y + h)) - Real.log (f y) - logD f y * h - logD2 f y * h ^ 2 / 2

noncomputable def B1_phi (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (y : ℝ) : ℝ :=
  ∫ z, |B1_rem f y (sig n l * z)| ∂(gaussianReal 0 1)

theorem B1_remE_eq (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    remE f n l x = ∑ i ∈ rest n, B1_phi f n l (x i) := rfl

theorem B1_rem_cont (hf : IsRegularTarget f) :
    Continuous (fun p : ℝ × ℝ => B1_rem f p.1 p.2) := by
  have hl : Continuous fun y => Real.log (f y) :=
    (B1_f_continuous hf).log (fun y => (hf.pos y).ne')
  have h1 : Continuous (logD f) := (B1_logD_contDiff hf).continuous
  have h2 : Continuous (logD2 f) := (B1_logD_contDiff hf).continuous_deriv le_rfl
  have h3 : Continuous fun p : ℝ × ℝ => Real.log (f (p.1 + p.2)) :=
    hl.comp (continuous_fst.add continuous_snd)
  unfold B1_rem
  exact ((h3.sub (hl.comp continuous_fst)).sub ((h1.comp continuous_fst).mul continuous_snd)).sub
    (((h2.comp continuous_fst).mul (continuous_snd.pow 2)).div_const 2)

theorem B1_gauss_sq_int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
  have := (memLp_two_iff_integrable_sq (memLp_id_gaussianReal (μ := 0) (v := 1) 2).1).1
    (memLp_id_gaussianReal 2)
  simpa using this

theorem B1_sig_sq (n : ℕ) (l : ℝ) (hn : 2 ≤ n) : sig n l ^ 2 = l ^ 2 / ((n : ℝ) - 1) := by
  have : (1 : ℝ) < n := by exact_mod_cast hn
  rw [sig, sigmaSq, Real.sq_sqrt (div_nonneg (sq_nonneg _) (by linarith))]

theorem B1_H_bound (hf : IsRegularTarget f) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ y h : ℝ, |B1_rem f y h| ≤ K * h ^ 2) (n : ℕ) (l y z : ℝ) :
    abs (((n : ℝ) - 1) * |B1_rem f y (sig n l * z)|) ≤ K * l ^ 2 * z ^ 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · have hs : sig n l = 0 ∨ ((n : ℝ) - 1) = 0 := by
      interval_cases n
      · left; unfold sig sigmaSq; rw [Real.sqrt_eq_zero']; norm_num
        exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by norm_num)
      · right; norm_num
    rcases hs with hs | hs
    · rw [hs, zero_mul]; simp [B1_rem]; positivity
    · rw [hs]; simp; positivity
  · have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := by exact_mod_cast hn
      linarith
    rw [abs_mul, abs_abs, abs_of_nonneg hn1]
    calc ((n : ℝ) - 1) * |B1_rem f y (sig n l * z)|
        ≤ ((n : ℝ) - 1) * (K * (sig n l * z) ^ 2) := mul_le_mul_of_nonneg_left (hK _ _) hn1
      _ = K * l ^ 2 * z ^ 2 := by
        rw [mul_pow, B1_sig_sq n l hn]
        have : (n : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < n := by exact_mod_cast hn
          linarith
        field_simp

theorem B1_sig_tendsto (l : ℝ) : Tendsto (fun n : ℕ => sig n l) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop |>.congr (fun n => by ring)
  have h2 : Tendsto (fun n : ℕ => sigmaSq n l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have := (Real.continuous_sqrt.tendsto 0).comp h2
  simpa [sig, Function.comp_def] using this

theorem B1_H_lim (hf : IsRegularTarget f) (l y z : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) - 1) * |B1_rem f y (sig n l * z)|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (2 * (l ^ 2 * z ^ 2 + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := B1_taylor2_small hf y ε' hε'0
  have hsz : Tendsto (fun n : ℕ => sig n l * z) atTop (𝓝 0) := by
    simpa using (B1_sig_tendsto l).mul_const z
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsz δ hδ
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hsn := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero] at hsn
  have hb := hδ' (sig n l * z) hsn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn2
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn2
    linarith
  calc ((n : ℝ) - 1) * |B1_rem f y (sig n l * z)|
      ≤ ((n : ℝ) - 1) * (ε' * (sig n l * z) ^ 2) := mul_le_mul_of_nonneg_left hb hn1
    _ = ε' * (l ^ 2 * z ^ 2) := by
        rw [mul_pow, B1_sig_sq n l hn2]; field_simp
    _ < ε := by
        rw [hε']
        have : 0 ≤ l ^ 2 * z ^ 2 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

theorem B1_H_int (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Integrable (fun p : ℝ × ℝ => ((n : ℝ) - 1) * |B1_rem f p.1 (sig n l * p.2)|)
      ((fLaw f).prod (gaussianReal 0 1)) := by
  have := B1_fLaw_prob hf
  obtain ⟨K, hK0, hK⟩ := B1_taylor2 hf
  refine Integrable.mono' ((B1_gauss_sq_int.const_mul (K * l ^ 2)).comp_snd (fLaw f)) ?_
    (ae_of_all _ fun p => ?_)
  · exact (continuous_const.mul ((B1_rem_cont hf).comp (continuous_fst.prodMk
      (continuous_const.mul continuous_snd))).abs).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    have := B1_H_bound hf K hK0 (fun y h => hK y h) n l p.1 p.2
    simpa [mul_assoc] using this

theorem B1_phi_tendsto (hf : IsRegularTarget f) (l : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) - 1) * ∫ y, B1_phi f n l y ∂(fLaw f)) atTop (𝓝 0) := by
  have := B1_fLaw_prob hf
  obtain ⟨K, hK0, hK⟩ := B1_taylor2 hf
  have heq : ∀ n : ℕ, ((n : ℝ) - 1) * ∫ y, B1_phi f n l y ∂(fLaw f) =
      ∫ p, ((n : ℝ) - 1) * |B1_rem f p.1 (sig n l * p.2)| ∂((fLaw f).prod (gaussianReal 0 1)) := by
    intro n
    rw [integral_prod _ (B1_H_int hf n l), ← integral_const_mul]
    congr 1; funext y
    rw [B1_phi, ← integral_const_mul]
  simp_rw [heq]
  have := tendsto_integral_of_dominated_convergence (μ := (fLaw f).prod (gaussianReal 0 1))
    (fun p : ℝ × ℝ => K * l ^ 2 * p.2 ^ 2)
    (F := fun (n : ℕ) (p : ℝ × ℝ) => ((n : ℝ) - 1) * |B1_rem f p.1 (sig n l * p.2)|)
    (f := fun _ => 0)
    (fun n => (B1_H_int hf n l).aestronglyMeasurable)
    ((B1_gauss_sq_int.const_mul (K * l ^ 2)).comp_snd (fLaw f) |>.congr
      (ae_of_all _ fun p => by simp [mul_assoc]))
    (fun n => ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact B1_H_bound hf K hK0 (fun y h => hK y h) n l p.1 p.2)
    (ae_of_all _ fun p => B1_H_lim hf l p.1 p.2)
  simpa using this

theorem B1_phi_nonneg (n : ℕ) (l y : ℝ) : 0 ≤ B1_phi f n l y :=
  integral_nonneg fun _ => abs_nonneg _

theorem B1_phi_meas (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    StronglyMeasurable (B1_phi f n l) := by
  have hc : Continuous (fun p : ℝ × ℝ => |B1_rem f p.1 (sig n l * p.2)|) :=
    ((B1_rem_cont hf).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))).abs
  exact hc.stronglyMeasurable.integral_prod_right'

theorem B1_phi_le (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    ∃ C : ℝ, ∀ y, B1_phi f n l y ≤ C := by
  obtain ⟨K, hK0, hK⟩ := B1_taylor2 hf
  refine ⟨∫ z, K * (sig n l * z) ^ 2 ∂(gaussianReal 0 1), fun y => ?_⟩
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ?_
    (ae_of_all _ fun z => hK y _)
  have : (fun z => K * (sig n l * z) ^ 2) = fun z => (K * sig n l ^ 2) * z ^ 2 := by
    funext z; ring
  rw [this]; exact B1_gauss_sq_int.const_mul _

theorem B1_remE_prob (hf : IsRegularTarget f) (l η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => target f n {x | η < remE f n l x}) atTop (𝓝 0) := by
  have := B1_fLaw_prob hf
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((((n : ℝ) - 1) * ∫ y, B1_phi f n l y ∂(fLaw f)) / η)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((B1_phi_tendsto hf l).div_const η)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  set π := Measure.pi fun _ : Fin n => fLaw f
  have htarget : target f n = π := rfl
  rw [htarget]
  obtain ⟨C, hC⟩ := B1_phi_le hf n l
  have hint1 : Integrable (B1_phi f n l) (fLaw f) :=
    Integrable.of_bound (B1_phi_meas hf n l).aestronglyMeasurable C
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (B1_phi_nonneg n l y)]; exact hC y)
  have hinti : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => B1_phi f n l (x i)) π :=
    fun i => (measurePreserving_eval (fun _ : Fin n => fLaw f) i).integrable_comp_of_integrable hint1
  have hint : Integrable (fun x : Fin n → ℝ => remE f n l x) π := by
    simp_rw [B1_remE_eq]; exact integrable_finset_sum _ fun i _ => hinti i
  have hI : ∫ x, remE f n l x ∂π = ((n : ℝ) - 1) * ∫ y, B1_phi f n l y ∂(fLaw f) := by
    simp_rw [B1_remE_eq]
    rw [integral_finset_sum _ fun i _ => hinti i,
      Finset.sum_congr rfl fun i _ => B1_integral_pi_eval n i
        (B1_phi_meas hf n l).aestronglyMeasurable,
      Finset.sum_const, nsmul_eq_mul, B1_card_rest n (by omega)]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := π)
    (ae_of_all _ fun x => by
      rw [B1_remE_eq]; exact Finset.sum_nonneg fun i _ => B1_phi_nonneg n l (x i)) hint η
  rw [hI] at hmk
  calc π {x | η < remE f n l x} ≤ π {x | η ≤ remE f n l x} :=
        measure_mono fun x (hx : η < remE f n l x) => (le_of_lt hx : η ≤ remE f n l x)
    _ = ENNReal.ofReal (π.real {x | η ≤ remE f n l x}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hη]; linarith)

end Roberts1997.RWM.B1



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM

variable {f : ℝ → ℝ}

theorem f_continuous (hf : IsRegularTarget f) : Continuous f := B1.B1_f_continuous hf

theorem hasDerivAt_logf (hf : IsRegularTarget f) (y : ℝ) :
    HasDerivAt (fun z => Real.log (f z)) (logD f y) y := B1.B1_hasDerivAt_logf hf y

theorem hasDerivAt_logD (hf : IsRegularTarget f) (y : ℝ) :
    HasDerivAt (logD f) (logD2 f y) y := B1.B1_hasDerivAt_logD hf y

theorem logD_continuous (hf : IsRegularTarget f) : Continuous (logD f) :=
  (B1.B1_logD_contDiff hf).continuous

theorem logD2_continuous (hf : IsRegularTarget f) : Continuous (logD2 f) :=
  (B1.B1_logD_contDiff hf).continuous_deriv le_rfl

theorem logD_lip (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ y z, |logD f y - logD f z| ≤ K * |y - z|) ∧ ∀ y, |logD2 f y| ≤ K :=
  B1.B1_logD_lip hf

theorem taylor1 (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y h : ℝ,
      |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K * h ^ 2 := B1.B1_taylor1 hf

theorem taylor2 (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y h : ℝ,
      |Real.log (f (y + h)) - Real.log (f y) - logD f y * h - logD2 f y * h ^ 2 / 2|
        ≤ K * h ^ 2 := B1.B1_taylor2 hf

theorem fisherI_pos (hf : IsRegularTarget f) : 0 < fisherI f := by
  have hint := B1.B1_logD_sq_int hf
  have hnn : 0 ≤ fun y => logD f y ^ 2 * f y := fun y => mul_nonneg (sq_nonneg _) (hf.pos y).le
  have hcont : Continuous fun y => logD f y ^ 2 * f y :=
    ((B1.B1_logD_contDiff hf).continuous.pow 2).mul (B1.B1_f_continuous hf)
  show 0 < ∫ y, logD f y ^ 2 * f y
  refine lt_of_le_of_ne (integral_nonneg hnn) (fun h0 => ?_)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 h0.symm
  have hz : (fun y => logD f y ^ 2 * f y) = 0 :=
    (Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hae
  have hd : ∀ x, deriv f x = 0 := by
    intro x
    have h0 : logD f x ^ 2 * f x = 0 := congrFun hz x
    have h2 : logD f x ^ 2 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h (hf.pos x).ne'
    have h1 : deriv f x / f x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    rcases div_eq_zero_iff.1 h1 with h | h
    · exact h
    · exact absurd h (hf.pos x).ne'
  have hc := is_const_of_deriv_eq_zero (B1.B1_differentiable hf) hd
  have hint1 := B1.B1_f_integrable hf
  have : f = fun _ => f 0 := funext fun x => hc x 0
  rw [this] at hint1
  have := (integrable_const_iff.1 hint1)
  rcases this with h | h
  · exact absurd h (hf.pos 0).ne'
  · have h' := h.measure_univ_lt_top
    simp [Real.volume_univ] at h'

theorem fisherI_eq (hf : IsRegularTarget f) : fisherI f = ∫ y, logD f y ^ 2 * f y := rfl

theorem good_prob (hf : IsRegularTarget f) (l : ℝ) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => target f n {x | η < |Rn f n x - fisherI f| ∨
      η < |Sn f n x - fisherI f| ∨ η < remE f n l x}) atTop (𝓝 0) := by
  have := B1.B1_fLaw_prob hf
  obtain ⟨K, hK0, -, hK2⟩ := B1.B1_logD_lip hf
  have hc2 : Continuous (logD2 f) := (B1.B1_logD_contDiff hf).continuous_deriv le_rfl
  have hc1 : Continuous (logD f) := (B1.B1_logD_contDiff hf).continuous

  have hR : Tendsto (fun n : ℕ => target f n {x | η < |Rn f n x - fisherI f|}) atTop (𝓝 0) := by
    have hg : MemLp (fun y => logD f y ^ 2) 2 (fLaw f) := by
      refine (memLp_two_iff_integrable_sq (hc1.pow 2).aestronglyMeasurable).2 ?_
      refine (B1.B1_integrable_fLaw hf).2 ?_
      refine (B1.B1_logD_pow_int hf 4 (by norm_num)).congr (ae_of_all _ fun y => ?_)
      show f y * |logD f y| ^ 4 = f y * (logD f y ^ 2) ^ 2
      rw [show |logD f y| ^ 4 = (|logD f y| ^ 2) ^ 2 by ring, sq_abs]
    have hm : ∫ y, logD f y ^ 2 ∂(fLaw f) = fisherI f := by
      rw [B1.B1_integral_fLaw hf, fisherI_eq hf]
      congr 1; funext y; ring
    exact B1.B1_pi_lln hg hm hη

  have hS : Tendsto (fun n : ℕ => target f n {x | η < |Sn f n x - fisherI f|}) atTop (𝓝 0) := by
    have hg : MemLp (fun y => -logD2 f y) 2 (fLaw f) :=
      MemLp.of_bound hc2.neg.aestronglyMeasurable K
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_neg]; exact hK2 y)
    have hm : ∫ y, -logD2 f y ∂(fLaw f) = fisherI f := by
      rw [integral_neg, B1.B1_integral_fLaw hf, B1.B1_int_logD2 hf, neg_neg]
    have := B1.B1_pi_lln hg hm hη
    refine this.congr fun n => ?_
    congr 1; ext x
    simp only [Set.mem_ofPred, Sn, Finset.sum_neg_distrib, neg_div]
  have hE := B1.B1_remE_prob hf l η hη
  have hsum := (hR.add hS).add hE
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => ?_)
  set A := {x : Fin n → ℝ | η < |Rn f n x - fisherI f|}
  set B := {x : Fin n → ℝ | η < |Sn f n x - fisherI f|}
  set C := {x : Fin n → ℝ | η < remE f n l x}
  calc target f n {x | η < |Rn f n x - fisherI f| ∨ η < |Sn f n x - fisherI f| ∨
        η < remE f n l x} ≤ target f n ((A ∪ B) ∪ C) := by
        refine measure_mono fun x hx => ?_
        rcases hx with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    _ ≤ target f n (A ∪ B) + target f n C := measure_union_le _ _
    _ ≤ target f n A + target f n B + target f n C := by
        gcongr
        exact measure_union_le _ _

end Roberts1997.RWM


