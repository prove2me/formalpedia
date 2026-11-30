-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.width_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:14:54.776549+00:00
-- url     : https://prove2.me/submissions/62f02841-8c1a-4bdc-aaff-fe62db7384c4

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert
import Theorems.hex_22.hex_30.Thm_HitRunGaps_Spectral_KV_smooth_mem_H1

open MeasureTheory
noncomputable section

namespace KVAux_width_bound
open HitRunGaps.Spectral

lemma geom {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hK : MeasurableSet K) (hfin : volume K ≠ ⊤)
    (hconv : Convex ℝ K) (u q : Space n) (hq : q ∈ K) (m h : ℝ) (hh : 0 ≤ h)
    (hqm : h ≤ inner ℝ u q - m) :
    ENNReal.ofReal ((h / (5 * n)) ^ 2) * volume K ≤
      3 * ∫⁻ z in K, ENNReal.ofReal ((inner ℝ u z - m) ^ 2) := by
  set t : ℝ := h / (5 * n) with ht
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 ≤ t := by positivity
  have hht : h = 5 * n * t := by rw [ht]; field_simp
  set T : Set (Space n) := {z | |inner ℝ u z - m| < t} with hT
  have hTm : MeasurableSet T := by
    have : IsOpen T := isOpen_lt (by fun_prop) continuous_const
    exact this.measurableSet
  set S := K ∩ T
  set A := K \ T
  have hSm : MeasurableSet S := hK.inter hTm
  have hAm : MeasurableSet A := hK.diff hTm
  have hsplit : volume S + volume A = volume K := measure_inter_add_sdiff K hTm
  -- Chebyshev
  have hcheb : ENNReal.ofReal (t ^ 2) * volume A ≤
      ∫⁻ z in K, ENNReal.ofReal ((inner ℝ u z - m) ^ 2) := by
    calc ENNReal.ofReal (t ^ 2) * volume A = ∫⁻ z in A, ENNReal.ofReal (t ^ 2) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in A, ENNReal.ofReal ((inner ℝ u z - m) ^ 2) := by
          apply setLIntegral_mono (by fun_prop)
          intro z hz
          apply ENNReal.ofReal_le_ofReal
          have h1 : t ≤ |inner ℝ u z - m| := not_lt.1 hz.2
          have := sq_le_sq' (by linarith [abs_nonneg (inner ℝ u z - m), neg_abs_le (inner ℝ u z - m)]) h1
          calc t ^ 2 ≤ |inner ℝ u z - m| ^ 2 := by nlinarith [abs_nonneg (inner ℝ u z - m)]
            _ = (inner ℝ u z - m) ^ 2 := sq_abs _
      _ ≤ ∫⁻ z in K, ENNReal.ofReal ((inner ℝ u z - m) ^ 2) :=
          lintegral_mono_set Set.sdiff_subset
  -- homothety
  set lam : ℝ := 1 - 1 / (2 * n) with hlam
  have hlam0 : 0 < lam := by
    rw [hlam]
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hlam1 : lam ≤ 1 := by
    rw [hlam]
    have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have h1lam : (1 - lam) * (2 * n) = 1 := by rw [hlam]; field_simp; ring
  set H := AffineMap.homothety q lam
  have hHapp : ∀ z, H z = q + lam • (z - q) := by
    intro z; simp only [H, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; abel
  have hHK : H '' S ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hHapp]
    exact hconv.add_smul_sub_mem hq hz.1 ⟨hlam0.le, hlam1⟩
  have hdisj : Disjoint S (H '' S) := by
    rw [Set.disjoint_left]
    rintro w hw ⟨z, hz, rfl⟩
    have hzT : |inner ℝ u z - m| < t := hz.2
    have hwT : |inner ℝ u (H z) - m| < t := hw.2
    rw [hHapp, inner_add_right, inner_smul_right, inner_sub_right] at hwT
    have ha := neg_abs_le (inner ℝ u z - m)
    have hb := le_abs_self (inner ℝ u q + lam * (inner ℝ u z - inner ℝ u q) - m)
    have hval : inner ℝ u q + lam * (inner ℝ u z - inner ℝ u q) - m =
        lam * (inner ℝ u z - m) + (1 - lam) * (inner ℝ u q - m) := by ring
    have hc : (1 - lam) * (inner ℝ u q - m) ≥ (1 - lam) * h :=
      mul_le_mul_of_nonneg_left hqm (by linarith)
    have hd : (1 - lam) * h = 5 / 2 * t := by
      rw [hht]; have := h1lam; nlinarith
    have he : lam * (inner ℝ u z - m) ≥ - t := by nlinarith
    linarith
  have hvolH : volume (H '' S) = ENNReal.ofReal (lam ^ n) * volume S := by
    rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hlam0 n)]
  have hbern : (1 / 2 : ℝ) ≤ lam ^ n := by
    have := one_add_mul_le_pow (a := - (1 / (2 * (n : ℝ)))) (by
      have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith) n
    have e1 : (1 : ℝ) + n * -(1 / (2 * n)) = 1 / 2 := by field_simp; ring
    have e2 : (1 : ℝ) + -(1 / (2 * n)) = lam := by rw [hlam]; ring
    rw [e1, e2] at this; exact this
  have hunion : volume S + ENNReal.ofReal (lam ^ n) * volume S ≤ volume K := by
    rw [← hvolH, ← measure_union' hdisj hSm]
    exact measure_mono (Set.union_subset Set.inter_subset_left hHK)
  -- real arithmetic
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have hAfin : volume A ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
  have hK3 : volume K ≤ 3 * volume A := by
    have r1 := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hSfin hAfin] at r1
    have r2 := (ENNReal.toReal_le_toReal (by finiteness) hfin).2 hunion
    rw [ENNReal.toReal_add hSfin (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at r2
    have hS0 := ENNReal.toReal_nonneg (a := volume S)
    rw [← ENNReal.toReal_le_toReal hfin (by finiteness), ENNReal.toReal_mul]
    simp only [ENNReal.toReal_ofNat]
    nlinarith
  calc ENNReal.ofReal (t ^ 2) * volume K ≤ ENNReal.ofReal (t ^ 2) * (3 * volume A) := by
        gcongr
    _ = 3 * (ENNReal.ofReal (t ^ 2) * volume A) := by ring
    _ ≤ 3 * ∫⁻ z in K, ENNReal.ofReal ((inner ℝ u z - m) ^ 2) := by gcongr


lemma memLp_cont {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    {E : Type} [NormedAddCommGroup E] (F : Space n → E) (hF : Continuous F) :
    MemLp F 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hF.continuousOn
  refine MemLp.of_bound hF.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem hopen.measurableSet (fun x hx => hC x (subset_closure hx))

lemma geomW {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hK : MeasurableSet K) (hfin : volume K ≠ ⊤)
    (hconv : Convex ℝ K) {x y : Space n} (hx : x ∈ K) (hy : y ∈ K) (m : ℝ) :
    ENNReal.ofReal ((‖y - x‖ ^ 2 / 2 / (5 * n)) ^ 2) * volume K ≤
      3 * ∫⁻ z in K, ENNReal.ofReal ((inner ℝ (y - x) z - m) ^ 2) := by
  set u := y - x with hu
  have hD : inner ℝ u y - inner ℝ u x = ‖u‖ ^ 2 := by
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
  have hh : 0 ≤ ‖u‖ ^ 2 / 2 := by positivity
  by_cases hc : ‖u‖ ^ 2 / 2 ≤ inner ℝ u y - m
  · exact geom hn hK hfin hconv u y hy m _ hh hc
  · have hc' : ‖u‖ ^ 2 / 2 ≤ inner ℝ (-u) x - -m := by
      rw [inner_neg_left]; linarith
    have := geom hn hK hfin hconv (-u) x hx (-m) _ hh hc'
    have e : ∀ z, (inner ℝ (-u) z - -m) ^ 2 = (inner ℝ u z - m) ^ 2 := by
      intro z; rw [inner_neg_left]; ring
    simp only [e] at this
    exact this

end KVAux_width_bound

open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {x y : Space n}
    (hx : x ∈ K) (hy : y ∈ K) :
    ENNReal.ofReal (‖x - y‖ ^ 2) ≤ 1024 * (n : ENNReal) ^ 2 * poincare K ∧
    ENNReal.ofReal (‖x - y‖ ^ 2) ≤ 1024 * (n : ENNReal) ^ 2 * covarianceNorm K := by
  set u := y - x with hu
  have hxy : ‖x - y‖ = ‖u‖ := norm_sub_rev x y
  rw [hxy]
  have hK : MeasurableSet K := hopen.measurableSet
  have hfin : volume K ≠ ⊤ := hbdd.measure_lt_top.ne
  have hpos : volume K ≠ 0 := (hopen.measure_pos volume ⟨x, hx⟩).ne'
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hfin
  set Vr := (volume K).toReal with hVr
  have hVr0 : 0 < Vr := ENNReal.toReal_pos hpos hfin
  have hV : volume K = ENNReal.ofReal Vr := (ENNReal.ofReal_toReal hfin).symm
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := ‖u‖ ^ 2 / 2 / (5 * n) with ht
  have ht2 : t ^ 2 * (100 * (n : ℝ) ^ 2) = ‖u‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [ht]; field_simp; ring
  have hc0 : (1024 * (n : ENNReal) ^ 2) ≠ 0 := by
    have : (n : ENNReal) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
  have hc0top : (1024 * (n : ENNReal) ^ 2) ≠ ⊤ := by finiteness
  have hc0R : (1024 * (n : ENNReal) ^ 2) = ENNReal.ofReal (1024 * (n : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
    norm_num
  -- the real inequality that finishes both parts
  have final : ∀ c : ℝ, 0 ≤ c → t ^ 2 ≤ 3 * c * ‖u‖ ^ 2 →
      ENNReal.ofReal (‖u‖ ^ 2) ≤ ENNReal.ofReal c * (1024 * (n : ENNReal) ^ 2) := by
    intro c hc h
    rw [hc0R, ← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    rcases eq_or_lt_of_le (sq_nonneg ‖u‖) with h0 | h0
    · rw [← h0]; positivity
    · have h1 : ‖u‖ ^ 2 * ‖u‖ ^ 2 ≤ 300 * (n : ℝ) ^ 2 * c * ‖u‖ ^ 2 := by
        rw [← ht2]; nlinarith [sq_nonneg (n : ℝ)]
      have h2 : ‖u‖ ^ 2 ≤ 300 * (n : ℝ) ^ 2 * c := le_of_mul_le_mul_right h1 h0
      nlinarith [sq_nonneg (n : ℝ)]
  constructor
  · -- Poincaré part
    set g : Space n → ℝ := ⇑(innerSL ℝ u) with hg
    have hgd : ContDiff ℝ 1 g := (innerSL ℝ u).contDiff
    obtain ⟨F, hFv, hFg⟩ := HitRunGaps.Spectral.KV.smooth_mem_H1 hopen hbdd g hgd
    have hpd : ∀ i z, HunterPDE.Shared.partialDeriv g i z = u.ofLp i := by
      intro i z
      simp only [HunterPDE.Shared.partialDeriv, hg]
      rw [ContinuousLinearMap.fderiv]
      simp [EuclideanSpace.inner_single_right]
    have hnorm : ∀ i, ‖F.grad i‖ ^ 2 = Vr * (u.ofLp i) ^ 2 := by
      intro i
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have e : ∫ a, inner ℝ ((F.grad i : Space n → ℝ) a) ((F.grad i : Space n → ℝ) a)
          ∂(volume.restrict K) = ∫ a in K, u.ofLp i * u.ofLp i :=
        integral_congr_ae ((hFg i).mono fun z hz => by
          simp only at hz
          simp [hz, hpd, pow_two])
      rw [e, setIntegral_const, smul_eq_mul, Measure.real, ← hVr]
      ring
    have hE : scalarEnergy F = ENNReal.ofReal (Vr * ‖u‖ ^ 2) := by
      unfold scalarEnergy
      simp only [hnorm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← Finset.mul_sum,
        EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    set M := (volume K).toReal⁻¹ * ∫ z in K, F.val z with hM
    have hvar : variance F.val = ∫⁻ z in K, ENNReal.ofReal ((inner ℝ u z - M) ^ 2) := by
      unfold variance
      exact lintegral_congr_ae (hFv.mono fun z hz => by
        simp only at hz
        simp only [hz, hg, innerSL_apply_apply, hM])
    have hgeo := KVAux_width_bound.geomW hn hK hfin hconv hx hy M
    rw [← ht] at hgeo
    have key : ∀ C ∈ {C : ENNReal | ∀ f : H1 K, variance f.val ≤ C * scalarEnergy f},
        ENNReal.ofReal (‖u‖ ^ 2) ≤ C * (1024 * (n : ENNReal) ^ 2) := by
      intro C hC
      by_cases hCt : C = ⊤
      · rw [hCt, ENNReal.top_mul hc0]; exact le_top
      have hv := hC F
      rw [hvar, hE] at hv
      have h3 := hgeo.trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ENNReal) ≤ 3))
      have h3r := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top)) h3
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sq_nonneg t), ENNReal.toReal_ofReal (by positivity)] at h3r
      simp only [ENNReal.toReal_ofNat] at h3r
      have hc := ENNReal.toReal_nonneg (a := C)
      have h4 : t ^ 2 ≤ 3 * C.toReal * ‖u‖ ^ 2 := by
        have h5 : t ^ 2 * Vr ≤ (3 * C.toReal * ‖u‖ ^ 2) * Vr := by
          rw [← hVr] at h3r; nlinarith
        exact le_of_mul_le_mul_right h5 hVr0
      have := final C.toReal hc h4
      rwa [ENNReal.ofReal_toReal hCt] at this
    rw [mul_comm]
    unfold poincare
    rw [← ENNReal.div_le_iff hc0 hc0top]
    exact le_sInf fun C hC => (ENNReal.div_le_iff hc0 hc0top).2 (key C hC)
  · -- covariance part
    set μ := uniform K with hμ
    have hμfin : IsFiniteMeasure μ := ⟨by
      rw [hμ, uniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hpos))
        hbdd.measure_lt_top⟩
    have hmem : MemLp id 2 μ :=
      (KVAux_width_bound.memLp_cont hopen hbdd id continuous_id).smul_measure
        (ENNReal.inv_ne_top.2 hpos)
    set Sg := FunctionalInequalities.Covariance.operator μ with hSg
    have hcov : ProbabilityTheory.covarianceBilin μ u u = inner ℝ (Sg u) u :=
      (FunctionalInequalities.Covariance.operator_inner μ u u).symm
    have hle : inner ℝ (Sg u) u ≤ ‖Sg‖ * ‖u‖ ^ 2 := by
      have h1 := real_inner_le_norm (Sg u) u
      have h2 := Sg.le_opNorm u
      nlinarith [norm_nonneg u]
    rw [ProbabilityTheory.covarianceBilin_apply hmem] at hcov
    set mbar := ∫ z, id z ∂μ with hmbar
    have hint : ∫ z, inner ℝ u (z - mbar) * inner ℝ u (z - mbar) ∂μ =
        (volume K)⁻¹.toReal * ∫ z in K, (inner ℝ u z - inner ℝ u mbar) ^ 2 := by
      rw [hμ, uniform, integral_smul_measure, smul_eq_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      rw [inner_sub_right]
      ring
    have hgeo := KVAux_width_bound.geomW hn hK hfin hconv hx hy (inner ℝ u mbar)
    rw [← ht] at hgeo
    have hI : Integrable (fun z => (inner ℝ u z - inner ℝ u mbar) ^ 2) (volume.restrict K) :=
      (KVAux_width_bound.memLp_cont hopen hbdd _ (by fun_prop)).integrable one_le_two
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun z => sq_nonneg _)] at hgeo
    have hgr := ENNReal.toReal_mono (by finiteness) hgeo
    have hI0 : 0 ≤ ∫ z in K, (inner ℝ u z - inner ℝ u mbar) ^ 2 :=
      integral_nonneg fun z => sq_nonneg _
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal hI0] at hgr
    simp only [ENNReal.toReal_ofNat] at hgr
    rw [hint, ENNReal.toReal_inv, ← hVr] at hcov
    rw [← hVr] at hgr
    set I := ∫ z in K, (inner ℝ u z - inner ℝ u mbar) ^ 2
    have hIeq : I = Vr * inner ℝ (Sg u) u := by
      rw [← hcov]; field_simp
    have h4 : t ^ 2 ≤ 3 * ‖Sg‖ * ‖u‖ ^ 2 := by
      have h5 : t ^ 2 * Vr ≤ (3 * ‖Sg‖ * ‖u‖ ^ 2) * Vr := by
        rw [hIeq] at hgr; nlinarith
      exact le_of_mul_le_mul_right h5 hVr0
    rw [covarianceNorm, mul_comm]
    exact final ‖Sg‖ (norm_nonneg _) h4
