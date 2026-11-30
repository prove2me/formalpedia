-- Prove2me | Definitions.hex_39.hex_20.Def_You2015_Asymp_Lib_DynF
-- name    : You2015_Asymp_Lib_DynF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:34:18.962787+00:00
-- url     : https://prove2.me/theorems/3920a402-ad92-516e-887f-b55a48df6867
-- title:
--   Support library for You et al. (2015): Dynkin telescoping — endpoint limit
-- statement:
--   The expected telescoping sum converges to $\mathbb E\,U(x(\sigma),r(\sigma),\sigma)-U(x_0,r_0,0)$, by right-continuity of $r$, continuity of $x$ and $U$, and dominated convergence. In addition, $U(x(\sigma),r(\sigma),\sigma)$, $\int_0^\sigma p$ and $\int_0^\sigma q$ are integrable, and their lower and Bochner integrals agree.
--
--   Used in the dyadic telescoping proof of the stopped Dynkin inequality behind Theorem 3.2 of You, Liu, Lu, Mao and Qiu (2015), for a hybrid SDE solution $x$ with Markov switching $r$, stopped at $\sigma\le T$ with $|x|\le R$ before $\sigma$, on the grid $t_k=kT/2^L$.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_8a.hex_5f.Def_You2015_Asymp_Lib_DynB
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace You2015.Asymp.Lib
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
  {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
  {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
  {K₁ K₂ K₃ : ℝ} {U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
  {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
  {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
  {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {T R : ℝ≥0} {σ : Ω → ℝ≥0} {p q : ℝ≥0 → Ω → ℝ}
theorem dynF_sigma_meas {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} (hσ : IsStop 𝓕 σ) :
    Measurable σ :=
  measurable_of_Iic fun t => 𝓕.le t _ (hσ t)
theorem dynF_Ps_gen {P : Measure Ω} [IsProbabilityMeasure P] {σ : Ω → ℝ≥0} {T : ℝ≥0}
    (hσm : Measurable σ) (hσT : ∀ ω, σ ω ≤ T) {h : ℝ≥0 → Ω → ℝ}
    (hm : Measurable (fun z : ℝ≥0 × Ω => h z.1 z.2)) (h0 : ∀ v ω, 0 ≤ h v ω) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ v < σ ω, h v ω ≤ C) :
    Integrable (dynPs h σ) P ∧
      ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ENNReal.ofReal (h v.toNNReal ω) ∂volume ∂P
        = ENNReal.ofReal (∫ ω, dynPs h σ ω ∂P) := by
  set C' : ℝ := max C 0 with hC'
  have hsec : ∀ ω, Measurable (fun v : ℝ => h v.toNNReal ω) := fun ω =>
    hm.comp (measurable_id.real_toNNReal.prodMk measurable_const)
  set F : Ω → ℝ → ℝ := fun ω v => (Set.Ico (0 : ℝ) (σ ω)).indicator (fun v => h v.toNNReal ω) v
    with hF
  have hFm : StronglyMeasurable (Function.uncurry F) := by
    have hset : MeasurableSet {z : Ω × ℝ | 0 ≤ z.2 ∧ z.2 < σ z.1} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd ((measurable_coe_nnreal_real.comp hσm).comp measurable_fst))
    have hm' : Measurable (fun z : Ω × ℝ => h z.2.toNNReal z.1) :=
      hm.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)
    have : Function.uncurry F = fun z : Ω × ℝ =>
        if z ∈ {z : Ω × ℝ | 0 ≤ z.2 ∧ z.2 < σ z.1} then h z.2.toNNReal z.1 else 0 := by
      funext z
      simp only [Function.uncurry, hF, Set.indicator_apply, Set.mem_Ico, Set.mem_ofPred_eq]
    rw [this]
    exact (Measurable.ite hset hm' measurable_const).stronglyMeasurable
  have hPsm : StronglyMeasurable (dynPs h σ) := by
    have h1 := StronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ)) hFm
    have h2 : (fun ω => ∫ v, F ω v) = dynPs h σ := by
      funext ω
      simp only [hF, dynPs]
      exact integral_indicator measurableSet_Ico
    rwa [h2] at h1
  have hvol : ∀ ω, volume (Set.Ico (0 : ℝ) (σ ω)) < ∞ := fun ω => by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hbd : ∀ᵐ ω ∂P, ∀ v ∈ Set.Ico (0 : ℝ) (σ ω), ‖h v.toNNReal ω‖ ≤ C' := by
    filter_upwards [hb] with ω hω v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _ _)]
    have : v.toNNReal < σ ω := by
      rw [Real.toNNReal_lt_iff_lt_coe hv.1]; exact hv.2
    exact (hω _ this).trans (le_max_left _ _)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hint : ∀ᵐ ω ∂P, IntegrableOn (fun v : ℝ => h v.toNNReal ω) (Set.Ico (0 : ℝ) (σ ω)) := by
    filter_upwards [hbd] with ω hω
    refine Integrable.mono' (g := fun _ => C') (integrableOn_const (hvol ω).ne)
      (hsec ω).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ hω)
  have hPs0 : ∀ ω, 0 ≤ dynPs h σ ω := fun ω =>
    setIntegral_nonneg measurableSet_Ico fun v _ => h0 _ _
  have hPsInt : Integrable (dynPs h σ) P := by
    refine Integrable.of_bound hPsm.aestronglyMeasurable (C' * T) ?_
    filter_upwards [hbd] with ω hω
    have := norm_setIntegral_le_of_norm_le_const (hvol ω) hω
    refine this.trans ?_
    gcongr
    rw [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
    exact_mod_cast hσT ω
  refine ⟨hPsInt, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hPsInt (ae_of_all _ hPs0)]
  apply lintegral_congr_ae
  filter_upwards [hint] with ω hω
  exact (ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ fun v => h0 _ _)).symm
theorem dynF_delta_le (τ t : ℝ≥0) (hτ : 0 < τ) : delta τ t ≤ t := by
  unfold delta
  have h := Nat.floor_le (a := t / τ) (by positivity)
  calc (⌊t / τ⌋₊ : ℝ≥0) * τ ≤ t / τ * τ := by gcongr
    _ = t := div_mul_cancel₀ t hτ.ne'
theorem dynF_LUs_bound (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∃ D : ℝ, ∀ᵐ ω ∂P, ∀ v < σ ω, |LUs Γ S f u g τ x U Ut Ux Uxx v ω| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := dynB_cbound H
  have hK1 : 0 < K₁ := H.h21.1
  have hK3 : 0 < K₃ := H.h22.1
  refine ⟨C + C * ((K₁ + K₃) * R) + C * (K₂ ^ 2 * R ^ 2) + (∑ i, ∑ j, |Γ i j|) * C, ?_⟩
  filter_upwards [H.hR] with ω hω v hv
  have hvT : v ≤ T := hv.le.trans (H.hσT ω)
  have hxv : ‖x v ω‖ ≤ R := hω v hv.le
  have hxd : ‖x (delta τ v) ω‖ ≤ R := hω _ ((dynF_delta_le τ v H.hτ).trans hv.le)
  obtain ⟨hU1, hU2, hU3, hU4⟩ := hC (S.r v ω) (x v ω) v hxv hvT
  have hR0 : (0 : ℝ) ≤ R := R.2
  have hdr : ‖drift S f u τ x v ω‖ ≤ (K₁ + K₃) * R := by
    have := drift_bound (S := S) (τ := τ) (x := x) H.h21 H.h22 v ω
    nlinarith
  have hT2 : |Ux (x v ω) (S.r v ω) v (drift S f u τ x v ω)| ≤ C * ((K₁ + K₃) * R) := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul hU3 hdr (norm_nonneg _) hC0
  have hT3 : |(1 / 2) * ∑ k, Uxx (x v ω) (S.r v ω) v (g (x v ω) (S.r v ω) v k)
      (g (x v ω) (S.r v ω) v k)| ≤ C * (K₂ ^ 2 * R ^ 2) := by
    have hg := diff_bound (S := S) (x := x) H.h21 v ω
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |∑ k, Uxx (x v ω) (S.r v ω) v (g (x v ω) (S.r v ω) v k) (g (x v ω) (S.r v ω) v k)|
        ≤ C * ∑ k, ‖g (x v ω) (S.r v ω) v k‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right hU4 (by positivity)
    have h2 : C * ∑ k, ‖g (x v ω) (S.r v ω) v k‖ ^ 2 ≤ C * (K₂ ^ 2 * R ^ 2) := by
      refine mul_le_mul_of_nonneg_left (hg.trans ?_) hC0
      gcongr
    have h3 : 0 ≤ C * (K₂ ^ 2 * R ^ 2) := by positivity
    linarith
  have hT4 : |∑ j, Γ (S.r v ω) j * U (x v ω) j v| ≤ (∑ i, ∑ j, |Γ i j|) * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |Γ (S.r v ω) j * U (x v ω) j v| ≤ ∑ j, |Γ (S.r v ω) j| * C := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hC j (x v ω) v hxv hvT).1 (abs_nonneg _)
      _ = (∑ j, |Γ (S.r v ω) j|) * C := by rw [Finset.sum_mul]
      _ ≤ (∑ i, ∑ j, |Γ i j|) * C := by
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, |Γ i j|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ _)) hC0
  unfold LUs
  have := abs_add_le (Ut (x v ω) (S.r v ω) v + Ux (x v ω) (S.r v ω) v (drift S f u τ x v ω)
      + (1 / 2) * ∑ k, Uxx (x v ω) (S.r v ω) v (g (x v ω) (S.r v ω) v k)
        (g (x v ω) (S.r v ω) v k)) (∑ j, Γ (S.r v ω) j * U (x v ω) j v)
  have := abs_add_le (Ut (x v ω) (S.r v ω) v + Ux (x v ω) (S.r v ω) v (drift S f u τ x v ω))
      ((1 / 2) * ∑ k, Uxx (x v ω) (S.r v ω) v (g (x v ω) (S.r v ω) v k)
        (g (x v ω) (S.r v ω) v k))
  have := abs_add_le (Ut (x v ω) (S.r v ω) v) (Ux (x v ω) (S.r v ω) v (drift S f u τ x v ω))
  linarith
theorem dynF_Ps_int (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) : Integrable (dynPs p σ) P := by
  obtain ⟨C, hC⟩ := H.hpb
  exact (dynF_Ps_gen (dynF_sigma_meas H.hσ) H.hσT H.hpm H.hp0 hC).1
theorem dynF_q_bound (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ v < σ ω, q v ω ≤ C := by
  obtain ⟨C, hC⟩ := H.hpb
  obtain ⟨D, hD⟩ := dynF_LUs_bound H
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD, H.hpq] with ω h1 h2 h3 v hv
  have := h1 v hv; have := h2 v hv; have := h3 v hv
  have := neg_abs_le (LUs Γ S f u g τ x U Ut Ux Uxx v ω)
  linarith
theorem dynF_Qs_int (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) : Integrable (dynPs q σ) P := by
  obtain ⟨C, hC⟩ := dynF_q_bound H
  exact (dynF_Ps_gen (dynF_sigma_meas H.hσ) H.hσT H.hqm H.hq0 hC).1
theorem dynF_lint_p (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ENNReal.ofReal (p v.toNNReal ω) ∂volume ∂P
      = ENNReal.ofReal (∫ ω, dynPs p σ ω ∂P) := by
  obtain ⟨C, hC⟩ := H.hpb
  exact (dynF_Ps_gen (dynF_sigma_meas H.hσ) H.hσT H.hpm H.hp0 hC).2
theorem dynF_lint_q (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ENNReal.ofReal (q v.toNNReal ω) ∂volume ∂P
      = ENNReal.ofReal (∫ ω, dynPs q σ ω ∂P) := by
  obtain ⟨C, hC⟩ := dynF_q_bound H
  exact (dynF_Ps_gen (dynF_sigma_meas H.hσ) H.hσT H.hqm H.hq0 hC).2
theorem dynF_grid_lt_iff {T : ℝ≥0} (hT : 0 < T) (L k : ℕ) (s : ℝ≥0) :
    grid T L k < s ↔ k < ⌈s * 2 ^ L / T⌉₊ := by
  rw [Nat.lt_ceil, grid, div_lt_iff₀ (by positivity), lt_div_iff₀ hT]
theorem dynF_kstar_le {T : ℝ≥0} (hT : 0 < T) (L : ℕ) {s : ℝ≥0} (hs : s ≤ T) :
    ⌈s * 2 ^ L / T⌉₊ ≤ 2 ^ L := by
  rw [Nat.ceil_le, div_le_iff₀ hT]
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hs (by positivity)
theorem dynF_grid_ge {T : ℝ≥0} (hT : 0 < T) (L : ℕ) (s : ℝ≥0) :
    s ≤ grid T L ⌈s * 2 ^ L / T⌉₊ := by
  rw [grid, le_div_iff₀ (by positivity)]
  have h := Nat.le_ceil (s * 2 ^ L / T)
  rw [div_le_iff₀ hT] at h
  exact h
theorem dynF_grid_lt {T : ℝ≥0} (hT : 0 < T) (L : ℕ) (s : ℝ≥0) :
    grid T L ⌈s * 2 ^ L / T⌉₊ < s + T / 2 ^ L := by
  have h := Nat.ceil_lt_add_one (bot_le (a := s * 2 ^ L / T))
  have h2 : (⌈s * 2 ^ L / T⌉₊ : ℝ≥0) * T < (s * 2 ^ L / T + 1) * T :=
    mul_lt_mul_of_pos_right h hT
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at h2
  rw [grid, div_lt_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  exact h2
theorem dynF_grid_le {T : ℝ≥0} (L k : ℕ) (hk : k ≤ 2 ^ L) : grid T L k ≤ T := by
  rw [grid, div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) bot_le
theorem dynF_grid_zero (T : ℝ≥0) (L : ℕ) : grid T L 0 = 0 := by simp [grid]
theorem dynF_S_eq {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω}
    (S : HybridSetup P m N Γ r₀) (U : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) {σ : Ω → ℝ≥0} {T : ℝ≥0} (hT : 0 < T)
    (hσT : ∀ ω, σ ω ≤ T) (L : ℕ) (ω : Ω) :
    dynS S U x σ T L ω = dynV S U x σ T L ⌈σ ω * 2 ^ L / T⌉₊ ω - dynV S U x σ T L 0 ω := by
  unfold dynS
  rw [← Finset.sum_range_add_sum_Ico _ (dynF_kstar_le hT L (hσT ω))]
  have h1 : ∑ k ∈ Finset.range ⌈σ ω * 2 ^ L / T⌉₊,
      dynChi σ T L k ω * (dynV S U x σ T L (k + 1) ω - dynV S U x σ T L k ω)
      = ∑ k ∈ Finset.range ⌈σ ω * 2 ^ L / T⌉₊,
        (dynV S U x σ T L (k + 1) ω - dynV S U x σ T L k ω) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [dynChi, if_pos ((dynF_grid_lt_iff hT L k (σ ω)).2 (Finset.mem_range.1 hk)), one_mul]
  have h2 : ∑ k ∈ Finset.Ico ⌈σ ω * 2 ^ L / T⌉₊ (2 ^ L),
      dynChi σ T L k ω * (dynV S U x σ T L (k + 1) ω - dynV S U x σ T L k ω) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [dynChi, if_neg (by rw [dynF_grid_lt_iff hT L k (σ ω)]; exact not_lt.2 (Finset.mem_Ico.1 hk).1),
      zero_mul]
  rw [h1, h2, add_zero, Finset.sum_range_sub (fun k => dynV S U x σ T L k ω)]
theorem dynF_tendsto_mesh (T : ℝ≥0) : Tendsto (fun L : ℕ => T / 2 ^ L) atTop (𝓝 0) := by
  have h := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num)).const_mul T
  rw [mul_zero] at h
  refine h.congr fun L => ?_
  simp [div_eq_mul_inv, inv_pow]
theorem dynF_V_tendsto {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω}
    (S : HybridSetup P m N Γ r₀) {U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
    {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hU : C21 U Ut Ux Uxx)
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) {σ : Ω → ℝ≥0} {T : ℝ≥0} (hT : 0 < T) (ω : Ω) :
    Tendsto (fun L => dynV S U x σ T L ⌈σ ω * 2 ^ L / T⌉₊ ω) atTop (𝓝 (dynUs S U x σ ω)) := by
  set gL : ℕ → ℝ≥0 := fun L => grid T L ⌈σ ω * 2 ^ L / T⌉₊ with hgL
  have hge : ∀ L, σ ω ≤ gL L := fun L => dynF_grid_ge hT L (σ ω)
  have hg : Tendsto gL atTop (𝓝 (σ ω)) := by
    have hup : Tendsto (fun L : ℕ => σ ω + T / 2 ^ L) atTop (𝓝 (σ ω)) := by
      simpa using (tendsto_const_nhds (x := σ ω)).add (dynF_tendsto_mesh T)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge
      (fun L => (dynF_grid_lt hT L (σ ω)).le)
  obtain ⟨ε, hε, hr⟩ := S.markov.right_cont ω (σ ω)
  have hev : ∀ᶠ L in atTop, gL L < σ ω + ε :=
    hg.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hlim : Tendsto (fun L => U (x (σ ω) ω) (S.r (σ ω) ω) (gL L)) atTop
      (𝓝 (dynUs S U x σ ω)) := by
    have hc := (hU.cont_U (S.r (σ ω) ω)).continuousAt (x := (x (σ ω) ω, σ ω))
    exact hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds hg)
  refine hlim.congr' ?_
  filter_upwards [hev] with L hL
  simp only [dynV, dynX]
  rw [min_eq_right (hge L), hr (gL L) (hge L) hL]
theorem dynF_S_int (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L : ℕ) :
    Integrable (dynS S U x σ T L) P := by
  have e : dynS S U x σ T L = fun ω =>
      ∑ k ∈ Finset.range (2 ^ L), (dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω
          + dynA3 S f u g τ x₀ x Uxx σ T L k ω)
        + dynZ S f u g τ x₀ x U Ux Uxx σ T L ω + dynWJ S x U σ T L ω
        + dynWR S f u τ x₀ x U Ux Uxx σ T L ω := funext (dyn_split L)
  rw [e]
  have hA : Integrable (fun ω => ∑ k ∈ Finset.range (2 ^ L), (dynA1 S x U σ T L k ω
      + dynA2 S f u τ x₀ x Ux σ T L k ω + dynA3 S f u g τ x₀ x Uxx σ T L k ω)) P :=
    integrable_finsetSum _ fun k _ =>
      ((dynB_int_A1 H L k).add (dynB_int_A2 H L k)).add (dynB_int_A3 H L k)
  have hZ : Integrable (dynZ S f u g τ x₀ x U Ux Uxx σ T L) P :=
    integrable_finsetSum _ fun k _ => dynB_int_Zk H L k
  have hWJ : Integrable (dynWJ S x U σ T L) P :=
    integrable_finsetSum _ fun k _ => dynB_int_WJk H L k
  have hWR : Integrable (dynWR S f u τ x₀ x U Ux Uxx σ T L) P :=
    integrable_finsetSum _ fun k _ => dynB_int_WRk H L k
  exact ((hA.add hZ).add hWJ).add hWR
theorem dynF_S_tendsto (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∀ᵐ ω ∂P, Tendsto (fun L => dynS S U x σ T L ω) atTop
      (𝓝 (dynUs S U x σ ω - U x₀ r₀ 0)) := by
  filter_upwards [dyn_init H.hx] with ω h0
  have e : (fun L => dynS S U x σ T L ω) =
      fun L => dynV S U x σ T L ⌈σ ω * 2 ^ L / T⌉₊ ω - U x₀ r₀ 0 := by
    funext L
    rw [dynF_S_eq S U x H.hT H.hσT L ω]
    congr 1
    simp only [dynV, dynX, dynF_grid_zero, h0.2]
    rw [show min (0 : ℝ≥0) (σ ω) = 0 from min_eq_left (by positivity), h0.1]
  rw [e]
  exact (dynF_V_tendsto S H.hU x H.hT ω).sub tendsto_const_nhds
theorem dynF_bounds (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, |dynUs S U x σ ω| ≤ C ∧ ∀ L, |dynS S U x σ T L ω| ≤ 2 * C := by
  obtain ⟨C, hC0, hC⟩ := dynB_cbound H
  refine ⟨C, hC0, ?_⟩
  filter_upwards [H.hR] with ω hω
  have hUs : |dynUs S U x σ ω| ≤ C := (hC _ _ _ (hω _ le_rfl) (H.hσT ω)).1
  refine ⟨hUs, fun L => ?_⟩
  rw [dynF_S_eq S U x H.hT H.hσT L ω]
  have h1 : |dynV S U x σ T L ⌈σ ω * 2 ^ L / T⌉₊ ω| ≤ C := by
    simp only [dynV, dynX]
    exact (hC _ _ _ (hω _ (min_le_right _ _))
      (dynF_grid_le L _ (dynF_kstar_le H.hT L (H.hσT ω)))).1
  have h2 : |dynV S U x σ T L 0 ω| ≤ C := by
    simp only [dynV, dynX]
    exact (hC _ _ _ (hω _ (min_le_right _ _)) (dynF_grid_le L 0 (Nat.zero_le _))).1
  calc _ ≤ |dynV S U x σ T L ⌈σ ω * 2 ^ L / T⌉₊ ω| + |dynV S U x σ T L 0 ω| := abs_sub _ _
    _ ≤ 2 * C := by linarith
theorem dynF_Us_int (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) : Integrable (dynUs S U x σ) P := by
  obtain ⟨C, hC0, hC⟩ := dynF_bounds H
  have hm : AEStronglyMeasurable (dynUs S U x σ) P := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun L ω => dynS S U x σ T L ω + U x₀ r₀ 0)
      (fun L => (dynF_S_int H L).aestronglyMeasurable.add aestronglyMeasurable_const) ?_
    filter_upwards [dynF_S_tendsto H] with ω hω
    simpa using hω.add (tendsto_const_nhds (x := U x₀ r₀ 0))
  refine Integrable.of_bound hm C ?_
  filter_upwards [hC] with ω hω
  rw [Real.norm_eq_abs]; exact hω.1
theorem dynF_lim (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    Tendsto (fun L => ∫ ω, dynS S U x σ T L ω ∂P) atTop
      (𝓝 (∫ ω, dynUs S U x σ ω ∂P - U x₀ r₀ 0)) := by
  obtain ⟨C, hC0, hC⟩ := dynF_bounds H
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun L ω => dynS S U x σ T L ω) (f := fun ω => dynUs S U x σ ω - U x₀ r₀ 0)
    (fun _ => 2 * C) (fun L => (dynF_S_int H L).aestronglyMeasurable) (integrable_const _)
    (fun L => by filter_upwards [hC] with ω hω; rw [Real.norm_eq_abs]; exact hω.2 L)
    (dynF_S_tendsto H)
  have e : ∫ ω, (dynUs S U x σ ω - U x₀ r₀ 0) ∂P = ∫ ω, dynUs S U x σ ω ∂P - U x₀ r₀ 0 := by
    rw [integral_sub (dynF_Us_int H) (integrable_const _), integral_const]
    simp
  rw [e] at hlim
  exact hlim
end You2015.Asymp.Lib


