-- Prove2me | solution 1 for BOLDSelect.Balance.bold_poisson_sample_size_ratio_unbounded_probability_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:14:41.98545+00:00
-- url     : https://prove2.me/submissions/b7379085-36f2-472c-a776-a76c42a187ab

import Theorems.hex_4a.hex_dc.Thm_BOLDSelect_Balance_bold_poisson_never_resamples_zero_mean
import Theorems.hex_b5.hex_e2.Thm_BOLDSelect_Balance_balanceSum_poisson
import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_97.hex_69.Thm_BOLDSelect_Balance_sampleCount_dichotomy
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ =
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
include hFam

lemma pf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((u * Real.log (u / θ) - u + θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x u θ hθ, if_pos hu]

lemma pp_rateE_ne_top (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) : rateE Fam x u θ ≠ ⊤ := by
  unfold rateE
  rw [pf_rateI_pos Fam hFam x u θ hu hθ]
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _)]
  exact ENNReal.ofReal_ne_top

lemma pf_rateI_zero (x : Fin M) (θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x 0 θ = ((θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x 0 θ hθ, if_neg (lt_irrefl 0), if_pos rfl]

lemma pf_rateI_top_θ (x : Fin M) (u θ : ℝ) (hθ : θ ≤ 0) (hne : u ≠ θ) :
    rateI Fam x u θ = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (not_lt.2 hθ)]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / (u - θ)))
  rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hd : u - θ ≠ 0 := sub_ne_zero.2 hne
  have : (|y| + 1) / (u - θ) * u - (|y| + 1) / (u - θ) * θ = |y| + 1 := by
    field_simp
  rw [this]; linarith [le_abs_self y]

lemma pz_rateE_top (x : Fin M) (u : ℝ) (hu : 0 < u) : rateE Fam x u 0 = ⊤ := by
  unfold rateE
  rw [pf_rateI_top_θ Fam hFam x u 0 le_rfl hu.ne']
  rfl

lemma pz_rateE_zero (x : Fin M) : rateE Fam x 0 0 = 0 := by
  unfold rateE rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (lt_irrefl 0)]
  simp [lintegral_dirac' _ (by fun_prop : Measurable fun ω : ℝ => ENNReal.ofReal (Real.exp (0 * id ω)))]

lemma pz_rateE_pos (x : Fin M) (t : ℝ) (ht : 0 < t) : rateE Fam x 0 t ≠ 0 := by
  unfold rateE
  rw [pf_rateI_zero Fam hFam x t ht]
  intro h
  rw [EReal.toENNReal_eq_zero_iff] at h
  have : t ≤ 0 := by exact_mod_cast h
  linarith

lemma pf_rateD (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateD Fam x u θ = Real.log (u / θ) := by
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u]
      fun v => v * (Real.log v - Real.log θ) - v + θ := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [pf_rateI_pos Fam hFam x v θ hv hθ, EReal.toReal_coe, Real.log_div hv.ne' hθ.ne']
  unfold rateD
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun v => v * (Real.log v - Real.log θ) - v + θ)
      (1 * (Real.log u - Real.log θ) + u * u⁻¹ - 1) u := by
    have h1 : HasDerivAt (fun v => Real.log v - Real.log θ) u⁻¹ u :=
      (Real.hasDerivAt_log hu.ne').sub_const _
    exact (((hasDerivAt_id u).mul h1).sub (hasDerivAt_id u)).add_const θ
  rw [hd.deriv, Real.log_div hu.ne' hθ.ne', mul_inv_cancel₀ hu.ne']
  ring

end family

lemma pp_root_pos {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (b y : Fin M) (hb : 0 < θ b) (hy : 0 < θ y) : 0 < root Fam N θ b y := by
  classical
  unfold root
  split_ifs with h
  · have hm : h.choose ∈ uIcc (θ b) (θ y) := h.choose_spec.1
    generalize h.choose = r at hm ⊢
    rcases le_total (θ b) (θ y) with hl | hl
    · rw [uIcc_of_le hl] at hm; linarith [hm.1]
    · rw [uIcc_of_ge hl] at hm; linarith [hm.1]
  · exact hb

lemma bz_root_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (b z : Fin M) (hb : 0 < θ b) (hz : θ z = 0) : 0 ≤ root Fam N θ b z := by
  classical
  unfold root
  split_ifs with h
  · have hm' : h.choose ∈ uIcc (θ b) (θ z) := h.choose_spec.1
    generalize h.choose = r at hm' ⊢
    rw [hz, uIcc_of_ge hb.le] at hm'
    exact hm'.1
  · exact hb.le

lemma pp_sampleCount_succ {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma pp_mean_pos {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (y : Fin M)
    (hθ0 : 0 < θ0 y) (hw : ∀ k, 0 ≤ w y k) (hw0 : 0 < w y 0) (n : ℕ) :
    0 < sampleMean θ0 w xs n y := by
  unfold sampleMean
  split_ifs with h
  · exact hθ0
  · have hN : 0 < sampleCount xs n y := Nat.pos_of_ne_zero h
    have hs : w y 0 ≤ ∑ k ∈ Finset.range (sampleCount xs n y), w y k :=
      Finset.single_le_sum (f := fun k => w y k) (fun k _ => hw k) (Finset.mem_range.2 hN)
    exact div_pos (by linarith) (by exact_mod_cast hN)

lemma pp_mean_one {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (z : Fin M)
    (n : ℕ) (h : sampleCount xs n z = 1) : sampleMean θ0 w xs n z = w z 0 := by
  unfold sampleMean; rw [h]; simp

/-- Pathwise freeze for Poisson BOLD: if all observations are nonnegative, every initial mean
is positive, the first observation of `z` is `0` and the first observation of every other
alternative is positive, then `z` is sampled at most once. -/
lemma pp_freeze {M : ℕ} (hM : 2 < M) (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (w : Fin M → ℕ → ℝ) (hw : ∀ x k, 0 ≤ w x k)
    (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs) (z : Fin M) (hz : w z 0 = 0)
    (hy : ∀ y, y ≠ z → 0 < w y 0) : ∀ n, sampleCount xs n z ≤ 1 := by
  classical
  have hpos : ∀ n y, y ≠ z → 0 < sampleMean θ0 w xs n y := fun n y hyz =>
    pp_mean_pos θ0 w xs y (hθ0 y) (hw y) (hy y hyz) n
  -- a third alternative besides any two
  have hthird : ∀ b : Fin M, ∃ y, y ≠ b ∧ y ≠ z := by
    intro b
    have hc : 0 < ((Finset.univ.erase b).erase z).card := by
      have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase b) (a := z)
      have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin M))) (a := b)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
    exact ⟨y, hy.2, hy.1⟩
  intro n
  induction n with
  | zero => simp [sampleCount]
  | succ n ih =>
    rw [pp_sampleCount_succ]
    rcases Nat.lt_or_ge (sampleCount xs n z) 1 with h0 | h1
    · split_ifs <;> omega
    have hN1 : sampleCount xs n z = 1 := le_antisymm ih h1
    have hθz : sampleMean θ0 w xs n z = 0 := by rw [pp_mean_one θ0 w xs z n hN1, hz]
    have hne : xs n ≠ z := by
      have hc := hxs n
      -- `z` is not a current best
      obtain ⟨y0, hy0, -⟩ := hthird z
      have hzarg : z ∉ argmaxSet (sampleMean θ0 w xs n) := by
        intro hm
        simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have := hm y0
        rw [hθz] at this
        linarith [hpos n y0 hy0]
      by_cases hcard : (argmaxSet (sampleMean θ0 w xs n)).card = 1
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
        have hbz : z ≠ b := by
          intro h; apply hzarg; rw [hb, h]; exact Finset.mem_singleton_self _
        obtain ⟨y, hyb, hyz⟩ := hthird b
        have hθb := hpos n b (Ne.symm hbz)
        have hθy := hpos n y hyz
        have hfin : gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y ≠ ⊤ := by
          have hr := pp_root_pos Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y hθb hθy
          unfold gammaRate
          exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (pp_rateE_ne_top Fam hFam b _ _ hr hθb), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (pp_rateE_ne_top Fam hFam y _ _ hr hθy)⟩
        exact bold_poisson_never_resamples_zero_mean Fam hFam (sampleCount xs n)
          (sampleMean θ0 w xs n) b z y hb hθb hbz hθz (by omega) hyb hfin (xs n) hc
      · intro hxz
        exact hzarg (hxz ▸ (hc.1 hcard).1)
    rw [if_neg hne]; omega

lemma px_hasSum (r : ℝ≥0) (γ : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ))
      (Real.exp (-r) * Real.exp (r * Real.exp γ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp γ)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [mul_div_assoc] using h

lemma px_lintegral (r : ℝ≥0) (γ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp γ - 1))) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  unfold poissonMeasure
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp (γ * n)) =
      ENNReal.ofReal (Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) γ]
    ring
  simp only [smul_eq_mul] at hterm ⊢
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (px_hasSum r γ).summable,
    (px_hasSum r γ).tsum_eq, ← Real.exp_add]
  congr 2; ring

lemma px_int (r : ℝ≥0) (γ : ℝ) :
    Integrable (fun w => Real.exp (γ * id w)) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  simp only [id]
  rw [px_lintegral]; exact ENNReal.ofReal_lt_top

lemma px_cgf (r : ℝ≥0) :
    cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = fun γ => (r : ℝ) * (Real.exp γ - 1) := by
  funext γ
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  have h := ofReal_integral_eq_lintegral_ofReal (px_int r γ) hnn
  simp only [id] at h
  rw [px_lintegral] at h
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp h
  simp only [cgf, mgf, id]
  rw [h2, Real.log_exp]

lemma px_deriv (r : ℝ≥0) (γ : ℝ) :
    deriv (cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) γ = (r : ℝ) * Real.exp γ := by
  rw [px_cgf r]
  have h := ((Real.hasDerivAt_exp γ).sub_const 1).const_mul (r : ℝ)
  exact h.deriv

lemma px_interior (r : ℝ≥0) :
    interior (integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) = Set.univ := by
  have : integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
    ext l; simp only [Set.mem_univ, iff_true]; exact px_int r l
  rw [this, interior_univ]

lemma pa_mean (r : ℝ≥0) :
    Integrable id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) ∧
      ∫ t, t ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = r := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) := by
    rw [px_interior]; trivial
  refine ⟨integrable_of_mem_interior_integrableExpSet h0, ?_⟩
  have h := deriv_cgf_zero h0
  rw [px_deriv, Real.exp_zero, mul_one] at h
  have hp : IsProbabilityMeasure ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [probReal_univ, div_one] at h
  exact h.symm



open BOLDSelect.Balance

lemma pq_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma pq_psi_pos (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) (hne : v ≠ θ) :
    0 < v * Real.log (v / θ) - v + θ := by
  have hne1 : θ / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hθ hv) hne1
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) < v * (θ / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma pq_between (A B l1 l2 U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < l1) (h2 : 0 < l2)
    (hlt : l2 < l1) (hU : U = Real.exp ((A * Real.log l1 + B * Real.log l2) / (A + B))) :
    l2 < U ∧ U < l1 := by
  have hlog := Real.log_lt_log h2 hlt
  rw [hU]
  constructor
  · have : Real.log l2 < (A * Real.log l1 + B * Real.log l2) / (A + B) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    exact (Real.exp_log h2).symm.trans_lt (Real.exp_lt_exp.2 this)
  · have : (A * Real.log l1 + B * Real.log l2) / (A + B) < Real.log l1 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact (Real.exp_lt_exp.2 this).trans_eq (Real.exp_log h1)

lemma pq_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v θ : ℝ) (hθ : 0 < θ) (hv : 0 < v) :
    rateE Fam x v θ = ENNReal.ofReal (v * Real.log (v / θ) - v + θ) := by
  unfold rateE
  rw [rateI_poisson Fam hFam x v θ hθ, if_pos hv]
  exact EReal.real_coe_toENNReal _


lemma pv_psi_lower' (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    (r - t) ^ 2 ≤ r ^ 2 * Real.log (r ^ 2 / t ^ 2) - r ^ 2 + t ^ 2 := by
  have hlog : Real.log (r ^ 2 / t ^ 2) = 2 * Real.log (r / t) := by
    rw [← div_pow, Real.log_pow]; push_cast; ring
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hr ht)
  rw [inv_div] at h1
  rw [hlog]
  have h3 : r ^ 2 * (1 - t / r) = r ^ 2 - r * t := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg r), h3]

lemma pv_psi_lower (U θ : ℝ) (hU : 0 < U) (hθ : 0 < θ) :
    (Real.sqrt U - Real.sqrt θ) ^ 2 ≤ U * Real.log (U / θ) - U + θ := by
  have h := pv_psi_lower' (Real.sqrt U) (Real.sqrt θ) (Real.sqrt_pos.2 hU) (Real.sqrt_pos.2 hθ)
  rwa [Real.sq_sqrt hU.le, Real.sq_sqrt hθ.le] at h

lemma pv_psi_upper (U θ : ℝ) (hU : 0 < U) (hθ : 0 < θ) :
    U * Real.log (U / θ) - U + θ ≤ (U - θ) ^ 2 / θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hU hθ)
  have h2 : U * Real.log (U / θ) ≤ U * (U / θ - 1) := mul_le_mul_of_nonneg_left h hU.le
  have e : U * (U / θ - 1) - U + θ = (U - θ) ^ 2 / θ := by field_simp; ring
  linarith

/-- quadratic comparison of the two Poisson rates at the weighted geometric mean -/
lemma pv_term (a k θs θx : ℝ) (ha : 0 < a) (hk : 0 ≤ k) (hx : 0 < θx) (hxs : θx < θs) (U : ℝ)
    (hU : U = Real.exp ((a * Real.log θs + k * Real.log θx) / (a + k))) :
    U * Real.log (U / θs) - U + θs ≤
      4 * (θs / θx) ^ 2 * (k / a) ^ 2 * (U * Real.log (U / θx) - U + θx) := by
  have hs : 0 < θs := hx.trans hxs
  have hU0 : 0 < U := by rw [hU]; exact Real.exp_pos _
  have hak : 0 < a + k := by linarith
  have hlogU : Real.log U = (a * Real.log θs + k * Real.log θx) / (a + k) := by
    rw [hU, Real.log_exp]
  have hL : Real.log θx < Real.log θs := Real.log_lt_log hx hxs
  have key : a * (Real.log θs - Real.log U) = k * (Real.log U - Real.log θx) := by
    rw [hlogU]; field_simp; ring
  have hLx : Real.log θx ≤ Real.log U := by
    rw [hlogU, le_div_iff₀ hak]; nlinarith
  have hLs : Real.log U ≤ Real.log θs := by
    rw [hlogU, div_le_iff₀ hak]; nlinarith
  have hUx : θx ≤ U := (Real.log_le_log_iff hx hU0).1 hLx
  have hUs : U ≤ θs := (Real.log_le_log_iff hU0 hs).1 hLs
  -- (A) θs - U ≤ θs (log θs - log U)
  have hA : θs - U ≤ θs * (Real.log θs - Real.log U) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hs hU0)
    rw [inv_div, Real.log_div hs.ne' hU0.ne'] at h1
    have : θs * (1 - U / θs) = θs - U := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hs.le]
  -- (B) log U - log θx ≤ (U - θx)/θx
  have hB : Real.log U - Real.log θx ≤ (U - θx) / θx := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hU0 hx)
    rw [Real.log_div hU0.ne' hx.ne'] at h1
    have : U / θx - 1 = (U - θx) / θx := by field_simp
    linarith
  -- (C) U - θx ≤ 2 √θs (√U - √θx)
  set E := Real.sqrt U - Real.sqrt θx with hE
  have hsU : Real.sqrt U ≤ Real.sqrt θs := Real.sqrt_le_sqrt hUs
  have hsx : Real.sqrt θx ≤ Real.sqrt U := Real.sqrt_le_sqrt hUx
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  have hC : U - θx ≤ 2 * Real.sqrt θs * E := by
    have e : U - θx = E * (Real.sqrt U + Real.sqrt θx) := by
      rw [hE]; nlinarith [Real.sq_sqrt hU0.le, Real.sq_sqrt hx.le]
    rw [e]
    have : Real.sqrt U + Real.sqrt θx ≤ 2 * Real.sqrt θs := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hE0]
  -- combine: a (θs - U) ≤ 2 θs √θs k / θx * E
  have hD : a * (θs - U) ≤ 2 * θs * Real.sqrt θs * k / θx * E := by
    have s1 : a * (θs - U) ≤ θs * (a * (Real.log θs - Real.log U)) := by nlinarith
    rw [key] at s1
    have s2 : θs * (k * (Real.log U - Real.log θx)) ≤ θs * (k * ((U - θx) / θx)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hk) hs.le
    have s3 : θs * (k * ((U - θx) / θx)) ≤ θs * (k * ((2 * Real.sqrt θs * E) / θx)) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply mul_le_mul_of_nonneg_left _ hk
      exact div_le_div_of_nonneg_right hC hx.le
    have e : θs * (k * ((2 * Real.sqrt θs * E) / θx)) = 2 * θs * Real.sqrt θs * k / θx * E := by
      ring
    linarith
  have hD0 : 0 ≤ a * (θs - U) := mul_nonneg ha.le (by linarith)
  have hsq : (a * (θs - U)) ^ 2 ≤ (2 * θs * Real.sqrt θs * k / θx * E) ^ 2 :=
    pow_le_pow_left₀ hD0 hD 2
  have hss : Real.sqrt θs ^ 2 = θs := Real.sq_sqrt hs.le
  have hup := pv_psi_upper U θs hU0 hs
  have hlow := pv_psi_lower U θx hU0 hx
  rw [← hE] at hlow
  -- (θs - U)^2 / θs ≤ 4 (θs/θx)^2 (k/a)^2 E^2
  have hmain : (U - θs) ^ 2 / θs ≤ 4 * (θs / θx) ^ 2 * (k / a) ^ 2 * E ^ 2 := by
    rw [div_le_iff₀ hs]
    have e1 : (U - θs) ^ 2 = (a * (θs - U)) ^ 2 / a ^ 2 := by field_simp; ring
    have e2 : (2 * θs * Real.sqrt θs * k / θx * E) ^ 2 =
        4 * θs ^ 2 * Real.sqrt θs ^ 2 * k ^ 2 / θx ^ 2 * E ^ 2 := by ring
    rw [e1, div_le_iff₀ (by positivity)]
    rw [e2, hss] at hsq
    have e3 : 4 * (θs / θx) ^ 2 * (k / a) ^ 2 * E ^ 2 * θs * a ^ 2 =
        4 * θs ^ 2 * θs * k ^ 2 / θx ^ 2 * E ^ 2 := by field_simp
    rw [e3]
    linarith
  have hfac : 0 ≤ 4 * (θs / θx) ^ 2 * (k / a) ^ 2 := by positivity
  calc U * Real.log (U / θs) - U + θs ≤ (U - θs) ^ 2 / θs := hup
    _ ≤ 4 * (θs / θx) ^ 2 * (k / a) ^ 2 * E ^ 2 := hmain
    _ ≤ 4 * (θs / θx) ^ 2 * (k / a) ^ 2 * (U * Real.log (U / θx) - U + θx) :=
        mul_le_mul_of_nonneg_left hlow hfac


lemma pv_term_enn (a k θs θx : ℝ) (ha : 0 < a) (hk : 0 ≤ k) (hx : 0 < θx) (hxs : θx < θs) (U : ℝ)
    (hU : U = Real.exp ((a * Real.log θs + k * Real.log θx) / (a + k))) :
    ENNReal.ofReal (U * Real.log (U / θs) - U + θs) /
        ENNReal.ofReal (U * Real.log (U / θx) - U + θx) ≤
      ENNReal.ofReal (4 * (θs / θx) ^ 2 * (k / a) ^ 2) := by
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (pv_term a k θs θx ha hk hx hxs U hU)

lemma pv_unique_lt {M : ℕ} (θ : Fin M → ℝ) (b x : Fin M) (hb : argmaxSet θ = {b}) (hxb : x ≠ b) :
    θ x < θ b := by
  have hbm : b ∈ argmaxSet θ := by rw [hb]; exact Finset.mem_singleton_self b
  simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hbm
  by_contra h; push_neg at h
  have : x ∈ argmaxSet θ := by
    simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y; exact (hbm y).trans h
  rw [hb, Finset.mem_singleton] at this; exact hxb this

lemma pv_freeze_count {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) (hx : ∀ᶠ n in atTop, xs n ≠ x) :
    ¬ Tendsto (fun n => sampleCount xs n x) atTop atTop := by
  intro ht
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hx
  have hconst : ∀ k, sampleCount xs (n0 + k) x = sampleCount xs n0 x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc, pp_sampleCount_succ, if_neg (hn0 _ (by omega)), ih, add_zero]
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (ht.eventually_gt_atTop (sampleCount xs n0 x))
  have := hn1 (n0 + n1) (by omega)
  rw [hconst] at this; omega

/-- Pathwise: a Poisson BOLD run with positive initial means and positive first observations
of every alternative other than `z`, along a path obeying the law of large numbers with
pairwise distinct limits, samples `z` at some stage. -/
lemma pv_samples {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (w : Fin M → ℕ → ℝ) (hw : ∀ x k, 0 ≤ w x k)
    (z : Fin M) (hw0 : ∀ y, y ≠ z → 0 < w y 0) (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop (𝓝 (μ x)))
    (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs) : ∃ n, xs n = z := by
  classical
  by_contra hnz
  push_neg at hnz
  have hNz : ∀ n, sampleCount xs n z = 0 := by
    intro n
    unfold sampleCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; exact hnz m
  have hθz : ∀ n, sampleMean θ0 w xs n z = θ0 z := by
    intro n; unfold sampleMean; rw [if_pos (hNz n)]
  have hpos : ∀ n x, 0 < sampleMean θ0 w xs n x := by
    intro n x
    by_cases hx : x = z
    · rw [hx, hθz]; exact hθ0 z
    · exact pp_mean_pos θ0 w xs x (hθ0 x) (hw x) (hw0 x hx) n
  -- Γ_{b,z} = 0 once `b` has been sampled
  have hGz : ∀ n b, b ≠ z → 0 < sampleCount xs n b →
      gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) b z = 0 := by
    intro n b hbz hb
    have hNb : (0 : ℝ) < sampleCount xs n b := by exact_mod_cast hb
    obtain ⟨-, hg⟩ := gammaRate_poisson Fam hFam (sampleCount xs n) (sampleMean θ0 w xs n) b z
      (hpos n b) (hpos n z) (by rw [hNz n]; omega) (sampleMean θ0 w xs n b)
      (by rw [hNz n]; push_cast; rw [zero_mul, add_zero, add_zero,
        mul_div_cancel_left₀ _ hNb.ne', Real.exp_log (hpos n b)])
    rw [hg, hNz n]; push_cast; simp
  -- Γ_{b,c} > 0 when both have been sampled and θ_c < θ_b
  have hGc : ∀ n b c, 0 < sampleCount xs n b → 0 < sampleCount xs n c →
      sampleMean θ0 w xs n c < sampleMean θ0 w xs n b →
      gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) b c ≠ 0 := by
    intro n b c hb hc hcb
    have hb' : (0 : ℝ) < sampleCount xs n b := by exact_mod_cast hb
    have hc' : (0 : ℝ) < sampleCount xs n c := by exact_mod_cast hc
    obtain ⟨hr, -⟩ := gammaRate_poisson Fam hFam (sampleCount xs n) (sampleMean θ0 w xs n) b c
      (hpos n b) (hpos n c) (by omega) _ rfl
    have hU := pq_between _ _ _ _ _ hb' hc' (hpos n b) (hpos n c) hcb rfl
    intro h0
    unfold gammaRate at h0
    rw [add_eq_zero] at h0
    have h2 := h0.2
    rw [hr, pq_rate Fam hFam c _ _ (hpos n c) (by linarith [hU.1, hpos n c]), mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · have : sampleCount xs n c = 0 := by exact_mod_cast h2
      omega
    · rw [ENNReal.ofReal_eq_zero] at h2
      linarith [pq_psi_pos _ _ (by linarith [hU.1, hpos n c]) (hpos n c) (ne_of_gt hU.1)]
  -- if `b` was never sampled and some `x` with smaller mean was, (12) holds at `b`
  have hB0 : ∀ n b x, sampleCount xs n b = 0 → 0 < sampleCount xs n x →
      sampleMean θ0 w xs n x < sampleMean θ0 w xs n b →
      1 < balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) b := by
    intro n b x hb0 hx hxb
    have hx' : (0 : ℝ) < sampleCount xs n x := by exact_mod_cast hx
    obtain ⟨hr, -⟩ := gammaRate_poisson Fam hFam (sampleCount xs n) (sampleMean θ0 w xs n) b x
      (hpos n b) (hpos n x) (by omega) (sampleMean θ0 w xs n x)
      (by rw [hb0]; push_cast; rw [zero_mul, zero_add, zero_add,
        mul_div_cancel_left₀ _ hx'.ne', Real.exp_log (hpos n x)])
    have hxb' : x ≠ b := by rintro rfl; omega
    have hterm : rateE Fam b (root Fam (sampleCount xs n) (sampleMean θ0 w xs n) b x)
        (sampleMean θ0 w xs n b) / rateE Fam x
        (root Fam (sampleCount xs n) (sampleMean θ0 w xs n) b x) (sampleMean θ0 w xs n x) = ⊤ := by
      rw [hr, pq_rate Fam hFam x _ _ (hpos n x) (hpos n x),
        pq_rate Fam hFam b _ _ (hpos n b) (hpos n x), div_self (hpos n x).ne', Real.log_one,
        show sampleMean θ0 w xs n x * 0 - sampleMean θ0 w xs n x + sampleMean θ0 w xs n x = 0 by
          ring, ENNReal.ofReal_zero]
      exact ENNReal.div_zero (ENNReal.ofReal_pos.2
        (pq_psi_pos _ _ (hpos n x) (hpos n b) (ne_of_lt hxb))).ne'
    have hle : ⊤ ≤ balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) b := by
      unfold balanceSum; rw [← hterm]
      exact Finset.single_le_sum (f := fun y => rateE Fam b
        (root Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y) (sampleMean θ0 w xs n b) /
          rateE Fam y (root Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y)
            (sampleMean θ0 w xs n y))
        (fun _ _ => zero_le') (Finset.mem_erase.2 ⟨hxb', Finset.mem_univ _⟩)
    rw [top_le_iff.1 hle]; exact ENNReal.one_lt_top
  -- once the chosen alternative has been sampled before, BOLD chooses inside the argmax
  have hstage : ∀ n, 1 ≤ n → 0 < sampleCount xs n (xs n) →
      xs n ∈ argmaxSet (sampleMean θ0 w xs n) ∧ ∀ b, argmaxSet (sampleMean θ0 w xs n) = {b} →
        1 < balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) b := by
    intro n hn hcpos
    have hc := hxs n
    have hx0 : 0 < sampleCount xs n (xs 0) :=
      Finset.card_pos.2 ⟨0, by simp only [Finset.mem_filter, Finset.mem_range, and_true]; omega⟩
    have key : ∀ b, argmaxSet (sampleMean θ0 w xs n) = {b} →
        1 < balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) b := by
      intro b hb
      by_contra h12
      obtain ⟨hcb, hmin⟩ := (hc.2 b hb).2 h12
      rcases Nat.eq_zero_or_pos (sampleCount xs n b) with hb0 | hbp
      · have h0b : xs 0 ≠ b := by intro h; rw [h] at hx0; omega
        exact h12 (hB0 n b (xs 0) hb0 hx0 (pv_unique_lt _ b _ hb h0b))
      · have hbz : b ≠ z := by intro h; rw [h, hNz] at hbp; omega
        have h1 := hmin z (Ne.symm hbz)
        rw [hGz n b hbz hbp, nonpos_iff_eq_zero] at h1
        exact hGc n b (xs n) hbp hcpos (pv_unique_lt _ b _ hb hcb) h1
    refine ⟨?_, key⟩
    by_cases hcard : (argmaxSet (sampleMean θ0 w xs n)).card = 1
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
      have := (hc.2 b hb).1 (key b hb)
      rw [hb, this]; exact Finset.mem_singleton_self b
    · exact (hc.1 hcard).1
  have hev : ∀ᶠ n in atTop, 0 < sampleCount xs n (xs n) := by
    have : ∀ᶠ n in atTop, ∀ x, xs n = x → 0 < sampleCount xs n x := by
      rw [Filter.eventually_all]; intro x
      by_cases h : ∃ m, xs m = x
      · obtain ⟨m, hm⟩ := h
        filter_upwards [eventually_gt_atTop m] with n hn _
        exact Finset.card_pos.2 ⟨m, by simp [hn, hm]⟩
      · push_neg at h
        exact Eventually.of_forall fun n hn => absurd hn (h n)
    filter_upwards [this] with n hn using hn _ rfl
  have hA : ∀ᶠ n in atTop, xs n ∈ argmaxSet (sampleMean θ0 w xs n) ∧
      ∀ b, argmaxSet (sampleMean θ0 w xs n) = {b} →
        1 < balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) b := by
    filter_upwards [hev, eventually_ge_atTop 1] with n h1 h2 using hstage n h2 h1
  -- two alternatives cannot both be sampled infinitely often
  have hTwo : ∀ s t, μ s < μ t → Tendsto (fun n => sampleCount xs n s) atTop atTop →
      Tendsto (fun n => sampleCount xs n t) atTop atTop → False := by
    intro s t hst hs ht
    have hs' := sampleMean_tendsto θ0 w xs s (μ s) (hLLN s) hs
    have ht' := sampleMean_tendsto θ0 w xs t (μ t) (hLLN t) ht
    apply pv_freeze_count xs s _ hs
    filter_upwards [hs'.eventually_lt ht' hst, hA] with n h1 h2
    intro hx
    have hm := h2.1
    rw [hx] at hm
    simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    linarith [hm t]
  obtain ⟨s, hs⟩ : ∃ s, Tendsto (fun n => sampleCount xs n s) atTop atTop := by
    by_contra hno
    push_neg at hno
    have hK : ∀ x, ∃ K : ℕ, ∀ᶠ n in atTop, sampleCount xs n x = K := fun x =>
      ((sampleCount_dichotomy θ0 w xs x).resolve_left (hno x)).imp fun K hK => hK.mono fun n h => h.1
    choose K hK using hK
    obtain ⟨n, h1, h2⟩ := ((Filter.eventually_all.2 hK).and (eventually_gt_atTop (Finset.univ.sum K))).exists
    have := sampleCount_sum xs n
    rw [Finset.sum_congr rfl (fun x _ => h1 x)] at this
    have h3 : Finset.univ.sum K = n := this
    omega
  have hzs : z ≠ s := by
    intro h
    rw [← h] at hs
    obtain ⟨n, hn⟩ := (hs.eventually_gt_atTop 0).exists
    rw [hNz] at hn; omega
  have hothers : ∀ x, x ≠ s → ∃ K : ℕ, ∀ᶠ n in atTop, sampleCount xs n x = K ∧ xs n ≠ x ∧
      sampleMean θ0 w xs n x =
        if K = 0 then θ0 x else (∑ k ∈ Finset.range K, w x k) / (K : ℝ) := by
    intro x hxs'
    refine (sampleCount_dichotomy θ0 w xs x).resolve_left (fun hx => ?_)
    have hne : μ x ≠ μ s := fun h => hxs' (hμ h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hTwo x s h hx hs
    · exact hTwo s x h hs hx
  choose! K hK using hothers
  set C : Fin M → ℝ := fun x =>
    if K x = 0 then θ0 x else (∑ k ∈ Finset.range (K x), w x k) / (K x : ℝ) with hC
  have hE : ∀ᶠ n in atTop, ∀ x, x ≠ s → sampleCount xs n x = K x ∧ xs n ≠ x ∧
      sampleMean θ0 w xs n x = C x := by
    rw [Filter.eventually_all]; intro x
    by_cases hx : x = s
    · exact Eventually.of_forall fun n h => absurd hx h
    · filter_upwards [hK x hx] with n hn _ using hn
  have hbig : ∀ᶠ n in atTop, ∀ x, x ≠ s → K x < sampleCount xs n s := by
    rw [Filter.eventually_all]; intro x
    filter_upwards [hs.eventually_gt_atTop (K x)] with n hn _ using hn
  have hθs := sampleMean_tendsto θ0 w xs s (μ s) (hLLN s) hs
  have hR : Tendsto (fun n => ∑ x ∈ Finset.univ.erase s,
      4 * (sampleMean θ0 w xs n s / C x) ^ 2 * ((K x : ℝ) / (sampleCount xs n s : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ x ∈ Finset.univ.erase s, 4 * (μ s / C x) ^ 2 * (0 : ℝ) ^ 2 := by simp
    rw [h0]
    apply tendsto_finsetSum
    intro x _
    have h2 : Tendsto (fun n => (K x : ℝ) / (sampleCount xs n s : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
    exact (tendsto_const_nhds.mul ((hθs.div_const (C x)).pow 2)).mul (h2.pow 2)
  obtain ⟨n, hAn, hEn, hbn, hRn⟩ :=
    (hA.and (hE.and (hbig.and (hR.eventually (gt_mem_nhds zero_lt_one))))).exists
  have hxsn : xs n = s := by
    by_contra h; exact (hEn (xs n) h).2.1 rfl
  have hNs : 0 < sampleCount xs n s := lt_of_le_of_lt (Nat.zero_le _) (hbn z hzs)
  have hargs : argmaxSet (sampleMean θ0 w xs n) = {s} := by
    have hsm : s ∈ argmaxSet (sampleMean θ0 w xs n) := hxsn ▸ hAn.1
    by_cases hcard : (argmaxSet (sampleMean θ0 w xs n)).card = 1
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
      rw [hb] at hsm ⊢; rw [Finset.mem_singleton.1 hsm]
    · exfalso
      have h1 : 1 < (argmaxSet (sampleMean θ0 w xs n)).card := by
        have := Finset.card_pos.2 ⟨s, hsm⟩; omega
      obtain ⟨y, hy, hys⟩ := Finset.exists_mem_ne h1 s
      have := ((hxs n).1 hcard).2 y hy
      rw [hxsn, (hEn y hys).1] at this
      have := hbn y hys
      omega
  have h12 := hAn.2 s hargs
  have hNs' : (0 : ℝ) < sampleCount xs n s := by exact_mod_cast hNs
  rw [balanceSum_poisson Fam hFam (sampleCount xs n) (sampleMean θ0 w xs n) (hpos n) s
    (fun x _ => by omega)
    (fun x => Real.exp (((sampleCount xs n s : ℝ) * Real.log (sampleMean θ0 w xs n s) +
      (sampleCount xs n x : ℝ) * Real.log (sampleMean θ0 w xs n x)) /
        ((sampleCount xs n s : ℝ) + (sampleCount xs n x : ℝ)))) (fun x => rfl)] at h12
  have hle : ∑ x ∈ Finset.univ.erase s,
      ENNReal.ofReal (Real.exp (((sampleCount xs n s : ℝ) * Real.log (sampleMean θ0 w xs n s) +
        (sampleCount xs n x : ℝ) * Real.log (sampleMean θ0 w xs n x)) /
          ((sampleCount xs n s : ℝ) + (sampleCount xs n x : ℝ))) *
        Real.log (Real.exp (((sampleCount xs n s : ℝ) * Real.log (sampleMean θ0 w xs n s) +
        (sampleCount xs n x : ℝ) * Real.log (sampleMean θ0 w xs n x)) /
          ((sampleCount xs n s : ℝ) + (sampleCount xs n x : ℝ))) / sampleMean θ0 w xs n s) -
        Real.exp (((sampleCount xs n s : ℝ) * Real.log (sampleMean θ0 w xs n s) +
        (sampleCount xs n x : ℝ) * Real.log (sampleMean θ0 w xs n x)) /
          ((sampleCount xs n s : ℝ) + (sampleCount xs n x : ℝ))) + sampleMean θ0 w xs n s) /
      ENNReal.ofReal (Real.exp (((sampleCount xs n s : ℝ) * Real.log (sampleMean θ0 w xs n s) +
        (sampleCount xs n x : ℝ) * Real.log (sampleMean θ0 w xs n x)) /
          ((sampleCount xs n s : ℝ) + (sampleCount xs n x : ℝ))) *
        Real.log (Real.exp (((sampleCount xs n s : ℝ) * Real.log (sampleMean θ0 w xs n s) +
        (sampleCount xs n x : ℝ) * Real.log (sampleMean θ0 w xs n x)) /
          ((sampleCount xs n s : ℝ) + (sampleCount xs n x : ℝ))) / sampleMean θ0 w xs n x) -
        Real.exp (((sampleCount xs n s : ℝ) * Real.log (sampleMean θ0 w xs n s) +
        (sampleCount xs n x : ℝ) * Real.log (sampleMean θ0 w xs n x)) /
          ((sampleCount xs n s : ℝ) + (sampleCount xs n x : ℝ))) + sampleMean θ0 w xs n x) ≤
      ENNReal.ofReal (∑ x ∈ Finset.univ.erase s,
        4 * (sampleMean θ0 w xs n s / C x) ^ 2 * ((K x : ℝ) / (sampleCount xs n s : ℝ)) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
    apply Finset.sum_le_sum
    intro x hx
    have hxs' : x ≠ s := (Finset.mem_erase.1 hx).1
    have := pv_term_enn (sampleCount xs n s) (sampleCount xs n x) (sampleMean θ0 w xs n s)
      (sampleMean θ0 w xs n x) hNs' (by positivity) (hpos n x)
      (pv_unique_lt _ s x hargs hxs') _ rfl
    rw [← (hEn x hxs').2.2, ← (hEn x hxs').1]
    exact this
  have := ENNReal.one_lt_ofReal.1 (h12.trans_le hle)
  linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ENNReal.ofReal (Real.exp (-μ xstar) * ∏ y ∈ Finset.univ.erase xstar, (1 - Real.exp (-μ y))) ≤
      P {ω | ∃ y, y ≠ xstar ∧ Tendsto (fun n => (sampleCount (fun m => X m ω) n y : ℝ) /
        (sampleCount (fun m => X m ω) n xstar : ℝ)) atTop atTop} := by
  classical
  set z := xstar with hzdef
  obtain ⟨y0, hy0⟩ : ∃ y : Fin M, y ≠ xstar := by
    by_cases h : xstar = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
  have hlaw : ∀ x k (S : Set ℝ), MeasurableSet S →
      P ((W x k) ⁻¹' S) = (poissonMeasure (μ x).toNNReal) ((Nat.cast : ℕ → ℝ) ⁻¹' S) := by
    intro x k S hS
    rw [← Measure.map_apply (hW.meas x k) hS, hW.law x k, hFam, if_pos (hμpos x),
      Measure.map_apply measurable_from_nat hS]
  have hnn : ∀ᵐ ω ∂P, ∀ x k, 0 ≤ W x k ω := by
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro k
    rw [ae_iff]
    have hset : {ω | ¬ 0 ≤ W x k ω} = (W x k) ⁻¹' Iio 0 := by
      ext ω; simp
    rw [hset, hlaw x k _ measurableSet_Iio]
    have : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 0 = ∅ := by
      ext n; simp
    rw [this, measure_empty]
  have hlaw' : ∀ x, Integrable id (Fam x (μ x)) ∧ ∫ t, t ∂(Fam x (μ x)) = μ x := by
    intro x
    rw [hFam, if_pos (hμpos x)]
    have := pa_mean (μ x).toNNReal
    rwa [Real.coe_toNNReal _ (hμpos x).le] at this
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0]; exact (hlaw' x).1
      exact (integrable_map_measure aestronglyMeasurable_id
        (hW.meas x 0).aemeasurable).1 h1
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) (fun k => W x k)) := by
      intro i j hij
      have := hW.indep.indepFun (i := (x, i)) (j := (x, j)) (by simpa using hij)
      exact this
    have hident : ∀ i, IdentDistrib (W x i) (W x 0) P P := fun i =>
      { aemeasurable_fst := (hW.meas x i).aemeasurable
        aemeasurable_snd := (hW.meas x 0).aemeasurable
        map_eq := by rw [hW.law x i, hW.law x 0] }
    have hmean : P[W x 0] = μ x := by
      have : ∫ ω, W x 0 ω ∂P = ∫ t, t ∂(P.map (W x 0)) := by
        exact (integral_map (f := fun t : ℝ => t) (hW.meas x 0).aemeasurable
          aestronglyMeasurable_id).symm
      rw [this, hW.law x 0]
      exact (hlaw' x).2
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  set S : Fin M → Set ℝ := fun x => if x = z then {0} else Ioi 0 with hSdef
  have hSm : ∀ x, MeasurableSet (S x) := by
    intro x; simp only [hSdef]; split_ifs
    · exact measurableSet_singleton 0
    · exact measurableSet_Ioi
  have hind : iIndepFun (fun x : Fin M => W x 0) P :=
    hW.indep.precomp (g := fun x : Fin M => (x, 0)) (fun a b h => (Prod.mk.inj h).1)
  have hprod : P (⋂ x, (W x 0) ⁻¹' S x) = ∏ x, P ((W x 0) ⁻¹' S x) :=
    hind.meas_iInter (fun x => ⟨S x, hSm x, rfl⟩)
  have hzero : ∀ x, (poissonMeasure (μ x).toNNReal) {0} = ENNReal.ofReal (Real.exp (-μ x)) := by
    intro x
    rw [poissonMeasure_singleton, Real.coe_toNNReal _ (hμpos x).le]
    simp
  have hfz : P ((W z 0) ⁻¹' S z) = ENNReal.ofReal (Real.exp (-μ z)) := by
    rw [hlaw z 0 _ (hSm z)]
    simp only [hSdef, if_pos rfl]
    have : (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} := by ext n; simp
    rw [this, hzero]
  have hfy : ∀ y, y ≠ z → P ((W y 0) ⁻¹' S y) = ENNReal.ofReal (1 - Real.exp (-μ y)) := by
    intro y hyz
    rw [hlaw y 0 _ (hSm y)]
    simp only [hSdef, if_neg hyz]
    have : (Nat.cast : ℕ → ℝ) ⁻¹' Ioi 0 = ({0} : Set ℕ)ᶜ := by
      ext n; simp [Nat.pos_iff_ne_zero]
    rw [this, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, hzero,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hEq : P (⋂ x, (W x 0) ⁻¹' S x) =
      ENNReal.ofReal (Real.exp (-μ z) * ∏ y ∈ Finset.univ.erase z, (1 - Real.exp (-μ y))) := by
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z), hfz,
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_prod_of_nonneg (fun y _ => by
        have : Real.exp (-μ y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hμpos y])
        linarith)]
    congr 1
    refine Finset.prod_congr rfl fun y hy => hfy y (Finset.ne_of_mem_erase hy)
  set G : Set Ω := {ω | (∀ x k, 0 ≤ W x k ω) ∧ W z 0 ω = 0 ∧ (∀ y, y ≠ z → 0 < W y 0 ω) ∧
    ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ)) atTop (𝓝 (μ x))}
    with hGdef
  have hGge : ENNReal.ofReal (Real.exp (-μ z) * ∏ y ∈ Finset.univ.erase z, (1 - Real.exp (-μ y))) ≤
      P G := by
    rw [← hEq]
    refine measure_mono_ae ?_
    filter_upwards [hnn, hslln] with ω h1 h2 hmem
    have hmem' : ∀ x, W x 0 ω ∈ S x := by
      intro x; exact Set.mem_iInter.1 hmem x
    have hz : W z 0 ω = 0 := by
      have := hmem' z; simpa [hSdef] using this
    have hy : ∀ y, y ≠ z → 0 < W y 0 ω := by
      intro y hyz; have := hmem' y; simpa [hSdef, hyz] using this
    exact ⟨h1, hz, hy, h2⟩
  refine hGge.trans (measure_mono ?_)
  intro ω hG
  obtain ⟨hw, hz, hy, hl⟩ := id hG
  obtain ⟨m, hm⟩ := pv_samples Fam hFam θ0 hθ0 (fun x k => W x k ω) hw z hy μ hμ hl
    (fun n => X n ω) (hX ω)
  have hone : ∀ᶠ n in atTop, sampleCount (fun m => X m ω) n z = 1 := by
    filter_upwards [eventually_gt_atTop m] with n hn
    have hfr := pp_freeze hM Fam hFam θ0 hθ0 (fun x k => W x k ω) hw (fun m => X m ω) (hX ω) z hz hy n
    have hposn : 0 < sampleCount (fun m => X m ω) n z :=
      Finset.card_pos.2 ⟨m, by simp [hn, hm]⟩
    omega
  have hmono : ∀ y, Monotone (fun n => sampleCount (fun m => X m ω) n y) := by
    intro y a b hab
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
  obtain ⟨y, hyz, hyt⟩ : ∃ y, y ≠ z ∧
      Tendsto (fun n => sampleCount (fun m => X m ω) n y) atTop atTop := by
    by_contra hno
    push_neg at hno
    have hbd : ∀ y, ∃ B : ℕ, ∀ n, y ≠ z → sampleCount (fun m => X m ω) n y < B := by
      intro y
      by_cases hyz : y = z
      · exact ⟨0, fun n h => absurd hyz h⟩
      · have hnt := hno y hyz
        rw [Filter.tendsto_atTop_atTop_iff_of_monotone (hmono y)] at hnt
        push_neg at hnt
        obtain ⟨B, hB⟩ := hnt
        exact ⟨B, fun n _ => hB n⟩
    choose B hB using hbd
    obtain ⟨n, h1, h2⟩ := (hone.and (eventually_gt_atTop (Finset.univ.sum B + 1))).exists
    have hsum := sampleCount_sum (fun m => X m ω) n
    have hle : ∑ y, sampleCount (fun m => X m ω) n y ≤ 1 + Finset.univ.sum B := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), h1]
      gcongr 1 + ?_
      calc ∑ y ∈ Finset.univ.erase z, sampleCount (fun m => X m ω) n y
          ≤ ∑ y ∈ Finset.univ.erase z, B y :=
            Finset.sum_le_sum fun y hy => (hB y n (Finset.ne_of_mem_erase hy)).le
        _ ≤ Finset.univ.sum B := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega
  refine ⟨y, hyz, ?_⟩
  refine (tendsto_natCast_atTop_atTop.comp hyt).congr' ?_
  filter_upwards [hone] with n hn
  simp [hn]
