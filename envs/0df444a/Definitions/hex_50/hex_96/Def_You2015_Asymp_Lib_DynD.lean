-- Prove2me | Definitions.hex_50.hex_96.Def_You2015_Asymp_Lib_DynD
-- name    : You2015_Asymp_Lib_DynD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:34:52.51003+00:00
-- url     : https://prove2.me/theorems/5096797b-e4a0-57a8-aefe-12e010e697d5
-- title:
--   Support library for You et al. (2015): Dynkin telescoping — Riemann-sum term
-- statement:
--   For every $\varepsilon>0$ and all large $L$, the expected main (Riemann-sum) term $Z_L$ of the telescoping sum satisfies
--   $$\mathbb E Z_L\le\mathbb E\Big[\int_0^\sigma p(s)\,ds-\int_0^\sigma q(s)\,ds\Big]+\varepsilon,$$
--   whenever $LU\le p-q$ before $\sigma$. The proof compares $Z_L$ pathwise with the integral of $LU$, using uniform continuity of $U$ and its derivatives on the ball, and the vanishing measure of grid-mode mismatches.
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
theorem dynD_grid_real (T : ℝ≥0) (L k : ℕ) : ((grid T L k : ℝ≥0) : ℝ) = k * dynDt T L := by
  unfold grid dynDt; push_cast; ring
theorem dynD_grid_succ (T : ℝ≥0) (L k : ℕ) :
    ((grid T L (k + 1) : ℝ≥0) : ℝ) = grid T L k + dynDt T L := by
  rw [dynD_grid_real, dynD_grid_real]; push_cast; ring
theorem dynD_dt_pos {T : ℝ≥0} (hT : 0 < T) (L : ℕ) : 0 < dynDt T L := by
  unfold dynDt; positivity
theorem dynD_grid_le_succ (T : ℝ≥0) (L k : ℕ) :
    ((grid T L k : ℝ≥0) : ℝ) ≤ grid T L (k + 1) := by
  rw [dynD_grid_succ]; have : 0 ≤ dynDt T L := by unfold dynDt; positivity
  linarith
theorem dynD_grid_zero (T : ℝ≥0) (L : ℕ) : grid T L 0 = 0 := by simp [grid]
theorem dynD_grid_top {T : ℝ≥0} (L : ℕ) : grid T L (2 ^ L) = T := by
  unfold grid; push_cast; field_simp
theorem dynD_dt_mul (T : ℝ≥0) (L : ℕ) : (2 ^ L : ℝ) * dynDt T L = T := by
  unfold dynDt; push_cast; field_simp
theorem dynD_lt_of_grid_lt {T : ℝ≥0} (hT : 0 < T) {L k : ℕ}
    (h : ((grid T L k : ℝ≥0) : ℝ) < T) : k < 2 ^ L := by
  rw [dynD_grid_real, ← dynD_dt_mul T L] at h
  have := lt_of_mul_lt_mul_right h (dynD_dt_pos hT L).le
  exact_mod_cast this
theorem dynD_succ_le_of_lt {T : ℝ≥0} {L k : ℕ} (hk : k < 2 ^ L) :
    ((grid T L (k + 1) : ℝ≥0) : ℝ) ≤ T := by
  rw [dynD_grid_real, ← dynD_dt_mul T L]
  have h0 : 0 ≤ dynDt T L := by unfold dynDt; positivity
  have : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ L := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_right this h0
theorem dynD_gridL {T : ℝ≥0} (hT : 0 < T) {L k : ℕ} {v : ℝ}
    (h1 : ((grid T L k : ℝ≥0) : ℝ) ≤ v) (h2 : v < grid T L (k + 1)) :
    gridL T L v.toNNReal = grid T L k := by
  unfold gridL
  congr 1
  have hv0 : 0 ≤ v := le_trans (NNReal.coe_nonneg _) h1
  rw [Real.coe_toNNReal _ hv0]
  rw [dynD_grid_succ, dynD_grid_real] at *
  have hd := dynD_dt_pos hT L
  have e : v * 2 ^ L / (T : ℝ) = v / dynDt T L := by
    rw [← dynD_dt_mul T L]; field_simp
  rw [e, Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hd]; exact h1
  · rw [div_lt_iff₀ hd]; linarith
theorem dynD_delta_le {τ : ℝ≥0} (hτ : 0 < τ) (t : ℝ≥0) : delta τ t ≤ t := by
  unfold delta
  have h := Nat.floor_le (a := t / τ) (by positivity)
  calc (⌊t / τ⌋₊ : ℝ≥0) * τ ≤ t / τ * τ := by gcongr
    _ = t := div_mul_cancel₀ t hτ.ne'
theorem dynD_split_sum {T : ℝ≥0} (L : ℕ) (h : ℝ → ℝ)
    (hh : IntegrableOn h (Set.Ioc 0 (T : ℝ))) :
    ∫ v in Set.Ioc 0 (T : ℝ), h v = ∑ k ∈ Finset.range (2 ^ L),
      ∫ v in Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1)), h v := by
  have hs := intervalIntegral.sum_integral_adjacent_intervals (f := h) (μ := volume)
    (a := fun k => ((grid T L k : ℝ≥0) : ℝ)) (n := 2 ^ L) (fun k hk => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (dynD_grid_le_succ T L k)]
      refine hh.mono_set (Set.Ioc_subset_Ioc ?_ (dynD_succ_le_of_lt hk))
      exact NNReal.coe_nonneg _)
  simp only [dynD_grid_zero, dynD_grid_top, NNReal.coe_zero] at hs
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)] at hs
  rw [← hs]
  exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_of_le (dynD_grid_le_succ T L k)
theorem dynD_uc_one {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (φ : EuclideanSpace ℝ (Fin n) × ℝ≥0 → F) (hφ : Continuous φ) (R T : ℝ≥0) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (y y' : EuclideanSpace ℝ (Fin n)) (t t' : ℝ≥0),
      ‖y‖ ≤ R → ‖y'‖ ≤ R → t ≤ T → t' ≤ T → dist y y' < δ → dist t t' < δ →
      ‖φ (y, t) - φ (y', t')‖ ≤ η := by
  set K : Set (EuclideanSpace ℝ (Fin n) × ℝ≥0) := Metric.closedBall 0 R ×ˢ Set.Icc 0 T
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have huc := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hφ.continuousOn)
  obtain ⟨δ, hδ, h⟩ := huc η hη
  filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' y y' t t' hy hy' ht ht' hyy htt
  have hp : (y, t) ∈ K := ⟨by simpa using hy, ⟨bot_le, ht⟩⟩
  have hp' : (y', t') ∈ K := ⟨by simpa using hy', ⟨bot_le, ht'⟩⟩
  have hd : dist (y, t) (y', t') < δ := by
    rw [Prod.dist_eq]; exact max_lt (hyy.trans hδ'.2) (htt.trans hδ'.2)
  rw [← dist_eq_norm]; exact (h _ hp _ hp' hd).le
theorem dynD_unif {n N : ℕ} {U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
    {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hU : C21 U Ut Ux Uxx) (R T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (i : Fin N) (y y' : EuclideanSpace ℝ (Fin n)) (t t' : ℝ≥0),
      ‖y‖ ≤ R → ‖y'‖ ≤ R → t ≤ T → t' ≤ T → dist y y' < δ → dist t t' < δ →
      |U y i t - U y' i t'| ≤ η ∧ |Ut y i t - Ut y' i t'| ≤ η ∧
        ‖Ux y i t - Ux y' i t'‖ ≤ η ∧ ‖Uxx y i t - Uxx y' i t'‖ ≤ η := by
  have h1 := Filter.eventually_all.2 fun i => dynD_uc_one _ (hU.cont_U i) R T hη
  have h2 := Filter.eventually_all.2 fun i => dynD_uc_one _ (hU.cont_Ut i) R T hη
  have h3 := Filter.eventually_all.2 fun i => dynD_uc_one _ (hU.cont_Ux i) R T hη
  have h4 := Filter.eventually_all.2 fun i => by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ≥0 => Uxx p.1 i p.2) :=
      hU.cont_Uxx i
    exact @dynD_uc_one n (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) _
      (fun p => Uxx p.1 i p.2) hc R T η hη
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, a1, a2, a3, a4⟩ :=
    (h0.and (h1.and (h2.and (h3.and h4)))).exists
  refine ⟨δ, hδ, fun i y y' t t' hy hy' ht ht' hyy htt => ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa [Real.norm_eq_abs] using a1 i y y' t t' hy hy' ht ht' hyy htt
  · simpa [Real.norm_eq_abs] using a2 i y y' t t' hy hy' ht ht' hyy htt
  · exact a3 i y y' t t' hy hy' ht ht' hyy htt
  · exact a4 i y y' t t' hy hy' ht ht' hyy htt
theorem dynD_path_unif {n : ℕ} {y : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hy : Continuous y)
    (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₂ > 0, ∀ t t' : ℝ≥0, t ≤ T → t' ≤ T → dist t t' < δ₂ → dist (y t) (y t') < δ := by
  have huc := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous hy.continuousOn)
  obtain ⟨δ₂, h2, h⟩ := huc δ hδ
  exact ⟨δ₂, h2, fun t t' ht ht' hd => h t ⟨bot_le, ht⟩ t' ⟨bot_le, ht'⟩ hd⟩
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
noncomputable def dynD_phi {P : Measure Ω} (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (σ : Ω → ℝ≥0) (T : ℝ≥0) (L k : ℕ) (ω : Ω) (v : ℝ) : ℝ :=
  (∑ j, Γ (S.r (grid T L k) ω) j * U (dynX x σ T L k ω) j (grid T L k))
  + Ut (dynX x σ T L (k + 1) ω) (S.r (grid T L k) ω) v.toNNReal
  + (Set.Iic ((σ ω : ℝ))).indicator (fun v => Ux (dynX x σ T L k ω) (S.r (grid T L k) ω)
      (grid T L k) (drift S f u τ x v.toNNReal ω)) v
  + (Set.Iic ((σ ω : ℝ))).indicator (fun v => (1 / 2) * ∑ c, Uxx (dynX x σ T L k ω)
      (S.r (grid T L k) ω) (grid T L k) (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
      (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)) v
theorem dynD_quad_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (w : Fin m → E) :
    |∑ c, B (w c) (w c)| ≤ ‖B‖ * ∑ c, ‖w c‖ ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have := B.le_opNorm₂ (w c) (w c)
  rw [Real.norm_eq_abs] at this
  nlinarith
theorem dynD_g_aesm (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    (ω : Ω) (c : Fin m) (a b : ℝ≥0) :
    AEStronglyMeasurable (fun v : ℝ => g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
      (volume.restrict (Set.Ioc (a : ℝ) b)) :=
  mart_sec_aem (X := fun s ω => g (x s ω) (S.r s ω) s c) (H.hx.ito c).1 a b ω
theorem dynD_gsum_le (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {ω : Ω} (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) {v : ℝ≥0} (hv : v ≤ σ ω) :
    ∑ c, ‖g (x v ω) (S.r v ω) v c‖ ^ 2 ≤ K₂ ^ 2 * R ^ 2 := by
  refine (diff_bound H.h21 v ω).trans ?_
  have := hR v hv
  gcongr
theorem dynD_drift_le (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {ω : Ω} (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) {v : ℝ≥0} (hv : v ≤ σ ω) :
    ‖drift S f u τ x v ω‖ ≤ (K₁ + K₃) * R := by
  have hK1 : 0 < K₁ := H.h21.1
  have hK3 : 0 < K₃ := H.h22.1
  refine (drift_bound H.h21 H.h22 v ω).trans ?_
  have h1 := hR v hv
  have h2 := hR _ ((dynD_delta_le H.hτ v).trans hv)
  calc K₁ * ‖x v ω‖ + K₃ * ‖x (delta τ v) ω‖ ≤ K₁ * R + K₃ * R := by gcongr
    _ = (K₁ + K₃) * R := by ring
theorem dynD_phi_int4 (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) (L k : ℕ) :
    IntegrableOn (fun _ : ℝ => ∑ j, Γ (S.r (grid T L k) ω) j * U (dynX x σ T L k ω) j (grid T L k))
      (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1))) ∧
    IntegrableOn (fun v : ℝ => Ut (dynX x σ T L (k + 1) ω) (S.r (grid T L k) ω) v.toNNReal)
      (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1))) ∧
    IntegrableOn ((Set.Iic ((σ ω : ℝ))).indicator (fun v => Ux (dynX x σ T L k ω)
      (S.r (grid T L k) ω) (grid T L k) (drift S f u τ x v.toNNReal ω)))
      (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1))) ∧
    IntegrableOn ((Set.Iic ((σ ω : ℝ))).indicator (fun v => (1 / 2) * ∑ c, Uxx (dynX x σ T L k ω)
      (S.r (grid T L k) ω) (grid T L k) (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
      (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)))
      (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1))) := by
  set a := grid T L k
  set b := grid T L (k + 1)
  set i := S.r a ω
  set y := dynX x σ T L k ω
  set ys := dynX x σ T L (k + 1) ω
  have h1 : IntegrableOn (fun _ : ℝ => ∑ j, Γ i j * U y j a) (Set.Ioc (a : ℝ) b) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have h2 : IntegrableOn (fun v : ℝ => Ut ys i v.toNNReal) (Set.Ioc (a : ℝ) b) := by
    have hc : Continuous (fun v : ℝ => Ut ys i v.toNNReal) :=
      (H.hU.cont_Ut i).comp (continuous_const.prodMk continuous_real_toNNReal)
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h3 : IntegrableOn ((Set.Iic ((σ ω : ℝ))).indicator
      (fun v => Ux y i a (drift S f u τ x v.toNNReal ω))) (Set.Ioc (a : ℝ) b) := by
    have hF : IntegrableOn (fun v : ℝ => drift S f u τ x v.toNNReal ω) (Set.Ioc (a : ℝ) b) :=
      (hω.2 b).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc
        (NNReal.coe_nonneg a) le_rfl))
    exact ((Ux y i a).integrable_comp hF).indicator measurableSet_Iic
  have h4 : IntegrableOn ((Set.Iic ((σ ω : ℝ))).indicator (fun v => (1 / 2) * ∑ c, Uxx y i a
      (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
      (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c))) (Set.Ioc (a : ℝ) b) := by
    refine Integrable.of_bound ?_ (‖Uxx y i a‖ * (K₂ ^ 2 * R ^ 2)) ?_
    · have hBc : Continuous (fun w : EuclideanSpace ℝ (Fin n) => Uxx y i a w w) :=
        (Uxx y i a).continuous₂.comp (continuous_id.prodMk continuous_id)
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Iic
      refine AEStronglyMeasurable.const_mul ?_ _
      exact Finset.aestronglyMeasurable_fun_sum _ fun c _ =>
        hBc.comp_aestronglyMeasurable (dynD_g_aesm H ω c a b)
    · refine Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ Set.Iic ((σ ω : ℝ))
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
        have hv' : v.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hv
        have hq := dynD_quad_bound (Uxx y i a)
          (fun c => g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
        have hs := dynD_gsum_le H hR hv'
        have h0 : 0 ≤ ‖Uxx y i a‖ := ContinuousLinearMap.opNorm_nonneg _
        have : |∑ c, Uxx y i a (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
            (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)| ≤ ‖Uxx y i a‖ * (K₂ ^ 2 * R ^ 2) :=
          hq.trans (mul_le_mul_of_nonneg_left hs h0)
        have h00 : 0 ≤ ‖Uxx y i a‖ * (K₂ ^ 2 * R ^ 2) := mul_nonneg h0 (by positivity)
        linarith
      · rw [Set.indicator_of_notMem hv]; simp
        exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
  exact ⟨h1, h2, h3, h4⟩
theorem dynD_phi_int (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) (L k : ℕ) :
    IntegrableOn (dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω)
      (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1))) := by
  obtain ⟨h1, h2, h3, h4⟩ := dynD_phi_int4 H hω hR L k
  exact ((h1.add h2).add h3).add h4
theorem dynD_split_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hF : IntegrableOn F (Set.Icc 0 s)) :
    ∫ v in Set.Icc 0 s, F v = (∫ v in Set.Icc 0 a, F v) + ∫ v in Set.Ioc a s, F v := by
  rw [← setIntegral_union (Set.disjoint_left.2 fun v h1 h2 => by
      simp only [Set.mem_Icc, Set.mem_Ioc] at h1 h2; linarith) measurableSet_Ioc
    (hF.mono_set (Set.Icc_subset_Icc le_rfl has)) (hF.mono_set (fun v hv => ⟨by
      have := hv.1; linarith, hv.2⟩))]
  rw [Set.Icc_union_Ioc_eq_Icc ha has]
theorem dynD_bilin {n : ℕ} (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    B w w = ∑ a, ∑ b, B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) * (w a * w b) := by
  have hw : w = ∑ a, w a • EuclideanSpace.single a (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring
theorem dynD_hab_int (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {ω : Ω} (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) (a b : ℝ≥0) (a' b' : Fin n) :
    IntegrableOn (fun v : ℝ => if v ≤ σ ω then
        ∑ c, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) a'
          * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) b' else 0)
      (Set.Ioc (a : ℝ) b) := by
  have he : (fun v : ℝ => if v ≤ σ ω then
        ∑ c, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) a'
          * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) b' else 0)
      = (Set.Iic ((σ ω : ℝ))).indicator (fun v : ℝ =>
        ∑ c, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) a'
          * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) b') := by
    funext v; simp [Set.indicator_apply]
  rw [he]
  refine Integrable.of_bound ?_ (K₂ ^ 2 * R ^ 2) ?_
  · refine AEStronglyMeasurable.indicator ?_ measurableSet_Iic
    refine Finset.aestronglyMeasurable_fun_sum _ fun c _ => ?_
    have hgc := dynD_g_aesm H ω c a b
    exact ((EuclideanSpace.proj a' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hgc).mul ((EuclideanSpace.proj b' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hgc)
  · refine Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ Set.Iic ((σ ω : ℝ))
    · rw [Set.indicator_of_mem hv, Real.norm_eq_abs]
      have hv' : v.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hv
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => ?_).trans
        (dynD_gsum_le H hR hv'))
      set w := g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c
      have h1 : ‖w a'‖ ≤ ‖w‖ := PiLp.norm_apply_le w a'
      have h2 : ‖w b'‖ ≤ ‖w‖ := PiLp.norm_apply_le w b'
      rw [Real.norm_eq_abs] at h1 h2
      rw [abs_mul, sq]
      exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hv]; simp; positivity
theorem dynD_Zk_eq (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) {L k : ℕ}
    (hk : grid T L k < σ ω) :
    dynZk S f u g τ x₀ x U Ux Uxx σ T L k ω =
      ∫ v in Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1)),
        dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v := by
  obtain ⟨i1, i2, i3, i4⟩ := dynD_phi_int4 H hω hR L k
  set a := grid T L k with ha
  set b := grid T L (k + 1) with hb
  set i := S.r a ω with hi
  set y := dynX x σ T L k ω with hy
  set ys := dynX x σ T L (k + 1) ω with hys
  have hab : (a : ℝ) ≤ b := dynD_grid_le_succ T L k
  have hab' : a ≤ b := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := NNReal.coe_nonneg a
  have hχ : dynChi σ T L k ω = 1 := by
    show (if grid T L k < σ ω then (1 : ℝ) else 0) = 1
    exact if_pos hk
  have I1 : ∫ v in Set.Ioc (a : ℝ) b, (∑ j, Γ i j * U y j a) = dynDt T L * ∑ j, Γ i j * U y j a := by
    rw [setIntegral_const, smul_eq_mul]
    simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
    rw [hb, dynD_grid_succ]; ring
  have I2 : ∫ v in Set.Ioc (a : ℝ) b, Ut ys i v.toNNReal = U ys i b - U ys i a := by
    have hc : Continuous (fun v : ℝ => Ut ys i v.toNNReal) :=
      (H.hU.cont_Ut i).comp (continuous_const.prodMk continuous_real_toNNReal)
    have hcU : Continuous (fun v : ℝ => U ys i v.toNNReal) :=
      (H.hU.cont_U i).comp (continuous_const.prodMk continuous_real_toNNReal)
    rw [← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcU.continuousOn
        (fun v hv => ?_) (hc.intervalIntegrable _ _)]
    · simp
    · have hv0 : 0 < v := lt_of_le_of_lt ha0 hv.1
      have h := H.hU.hasDerivWithinAt_t ys i v.toNNReal
      rw [Real.coe_toNNReal _ hv0.le] at h
      exact h.hasDerivAt (Ici_mem_nhds hv0)
  have I3 : ∫ v in Set.Ioc (a : ℝ) b, (Set.Iic ((σ ω : ℝ))).indicator
      (fun v => Ux y i a (drift S f u τ x v.toNNReal ω)) v =
      Ux y i a ((ys - y) - (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω)) := by
    set s : ℝ≥0 := min b (σ ω) with hs
    have hs' : ((s : ℝ≥0) : ℝ) = min (b : ℝ) (σ ω) := NNReal.coe_min _ _
    have has : a ≤ s := le_min hab' hk.le
    have has' : (a : ℝ) ≤ s := by exact_mod_cast has
    have hF : IntegrableOn (fun v : ℝ => drift S f u τ x v.toNNReal ω) (Set.Ioc (a : ℝ) s) :=
      (hω.2 s).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha0 le_rfl))
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic]
    rw [show (b : ℝ) ⊓ (σ ω : ℝ) = (s : ℝ) from hs'.symm]
    rw [ContinuousLinearMap.integral_comp_comm _ hF]
    congr 1
    have hy' : y = x a ω := by
      simp only [hy, dynX]; exact congrArg (fun t => x t ω) (min_eq_left hk.le)
    have hys' : ys = x s ω := rfl
    have hMa : dynM S f u τ x₀ x σ T L k ω = martC S f u τ x₀ x a ω := by
      simp only [dynM, ← ha, min_eq_left hk.le]
    have hMb : dynM S f u τ x₀ x σ T L (k + 1) ω = martC S f u τ x₀ x s ω := rfl
    have e1 := x_eq_martC (x₀ := x₀) hω s
    have e2 := x_eq_martC (x₀ := x₀) hω a
    have hsp := dynD_split_Icc (F := fun v : ℝ => drift S f u τ x v.toNNReal ω) ha0 has' (hω.2 s)
    rw [hy', hys', hMa, hMb, e1, e2, hsp]
    abel
  have I4 : ∫ v in Set.Ioc (a : ℝ) b, (Set.Iic ((σ ω : ℝ))).indicator (fun v => (1 / 2) * ∑ c,
      Uxx y i a (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
      (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)) v =
      (1 / 2) * ∑ a', ∑ b', Uxx y i a (EuclideanSpace.single a' 1) (EuclideanSpace.single b' 1)
        * dynIto S g x σ T L k ω a' b' := by
    have hpt : (Set.Iic ((σ ω : ℝ))).indicator (fun v => (1 / 2) * ∑ c,
        Uxx y i a (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
        (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)) = fun v =>
        (1 / 2) * ∑ a', ∑ b', Uxx y i a (EuclideanSpace.single a' 1) (EuclideanSpace.single b' 1)
          * (if v ≤ (σ ω : ℝ) then ∑ c, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) a'
            * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) b' else 0) := by
      funext v
      by_cases hv : v ≤ (σ ω : ℝ)
      · rw [Set.indicator_of_mem (show v ∈ Set.Iic ((σ ω : ℝ)) from hv)]
        simp only [hv, if_true]
        congr 1
        simp_rw [dynD_bilin (Uxx y i a), Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
      · rw [Set.indicator_of_notMem (show v ∉ Set.Iic ((σ ω : ℝ)) from hv)]
        simp [hv]
    rw [hpt, integral_const_mul, integral_finset_sum _ (fun a' _ => integrable_finset_sum _
      (fun b' _ => (dynD_hab_int H hR a b a' b').const_mul _))]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [integral_finset_sum _ (fun b' _ => (dynD_hab_int H hR a b a' b').const_mul _)]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [integral_const_mul]
    rfl
  have hsplit : ∫ v in Set.Ioc (a : ℝ) b, dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v =
      (∫ v in Set.Ioc (a : ℝ) b, (∑ j, Γ i j * U y j a))
      + (∫ v in Set.Ioc (a : ℝ) b, Ut ys i v.toNNReal)
      + (∫ v in Set.Ioc (a : ℝ) b, (Set.Iic ((σ ω : ℝ))).indicator
          (fun v => Ux y i a (drift S f u τ x v.toNNReal ω)) v)
      + (∫ v in Set.Ioc (a : ℝ) b, (Set.Iic ((σ ω : ℝ))).indicator (fun v => (1 / 2) * ∑ c,
          Uxx y i a (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
          (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)) v) := by
    have e1 := integral_add' ((i1.add i2).add i3) i4
    rw [integral_add' (i1.add i2) i3, integral_add' i1 i2] at e1
    exact e1
  rw [hsplit, I1, I2, I3, I4]
  simp only [dynZk, hχ, one_mul]
  rfl
theorem dynD_G_bound {E : Type*} {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (U : E → Fin N → ℝ≥0 → ℝ)
    {C : ℝ} (i : Fin N) (y : E) (t : ℝ≥0) (hC : ∀ j, |U y j t| ≤ C) :
    |∑ j, Γ i j * U y j t| ≤ (∑ i, ∑ j, |Γ i j|) * C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |Γ i j * U y j t| ≤ ∑ j, |Γ i j| * C := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC j) (abs_nonneg _)
    _ = (∑ j, |Γ i j|) * C := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, |Γ i j|) * C := by
        refine mul_le_mul_of_nonneg_right ?_ hC0
        exact Finset.single_le_sum (f := fun i => ∑ j, |Γ i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
noncomputable def dynD_M (Γ : Matrix (Fin N) (Fin N) ℝ) (K₁ K₂ K₃ : ℝ) (R : ℝ≥0) (C : ℝ) : ℝ :=
  C * ((∑ i, ∑ j, |Γ i j|) + 1 + (K₁ + K₃) * R + K₂ ^ 2 * R ^ 2)
theorem dynD_LUs_bound (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0), ‖y‖ ≤ R → t ≤ T →
      |U y i t| ≤ C ∧ |Ut y i t| ≤ C ∧ ‖Ux y i t‖ ≤ C ∧ ‖Uxx y i t‖ ≤ C)
    {ω : Ω} (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) {v : ℝ≥0} (hv : v ≤ σ ω) :
    |LUs Γ S f u g τ x U Ut Ux Uxx v ω| ≤ dynD_M Γ K₁ K₂ K₃ R C := by
  have hvT : v ≤ T := hv.trans (H.hσT ω)
  have hx := hR v hv
  obtain ⟨-, c2, c3, c4⟩ := hC (S.r v ω) (x v ω) v hx hvT
  have hG := dynD_G_bound Γ U (S.r v ω) (x v ω) v (fun j => (hC j _ v hx hvT).1)
  have hF := dynD_drift_le H hR hv
  have hg := dynD_gsum_le H hR hv
  have hq := dynD_quad_bound (Uxx (x v ω) (S.r v ω) v) (fun c => g (x v ω) (S.r v ω) v c)
  have hK1 : 0 < K₁ := H.h21.1
  have hK3 : 0 < K₃ := H.h22.1
  have h3 : |Ux (x v ω) (S.r v ω) v (drift S f u τ x v ω)| ≤ C * ((K₁ + K₃) * R) := by
    rw [← Real.norm_eq_abs]
    refine ((Ux (x v ω) (S.r v ω) v).le_opNorm _).trans ?_
    exact mul_le_mul c3 hF (norm_nonneg _) hC0
  have h4 : |∑ c, Uxx (x v ω) (S.r v ω) v (g (x v ω) (S.r v ω) v c) (g (x v ω) (S.r v ω) v c)|
      ≤ C * (K₂ ^ 2 * R ^ 2) :=
    hq.trans (mul_le_mul c4 hg (Finset.sum_nonneg fun _ _ => by positivity) hC0)
  unfold LUs dynD_M
  have hs := abs_add_le (Ut (x v ω) (S.r v ω) v + Ux (x v ω) (S.r v ω) v (drift S f u τ x v ω)
    + (1 / 2) * ∑ c, Uxx (x v ω) (S.r v ω) v (g (x v ω) (S.r v ω) v c) (g (x v ω) (S.r v ω) v c))
    (∑ j, Γ (S.r v ω) j * U (x v ω) j v)
  have hs2 := abs_add_le (Ut (x v ω) (S.r v ω) v + Ux (x v ω) (S.r v ω) v (drift S f u τ x v ω))
    ((1 / 2) * ∑ c, Uxx (x v ω) (S.r v ω) v (g (x v ω) (S.r v ω) v c) (g (x v ω) (S.r v ω) v c))
  have hs3 := abs_add_le (Ut (x v ω) (S.r v ω) v) (Ux (x v ω) (S.r v ω) v (drift S f u τ x v ω))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hs2
  have hR0 : (0 : ℝ) ≤ R := NNReal.coe_nonneg R
  have : 0 ≤ C * (K₂ ^ 2 * R ^ 2) := by positivity
  nlinarith
theorem dynD_phi_bound (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0), ‖y‖ ≤ R → t ≤ T →
      |U y i t| ≤ C ∧ |Ut y i t| ≤ C ∧ ‖Ux y i t‖ ≤ C ∧ ‖Uxx y i t‖ ≤ C)
    {ω : Ω} (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) {L k : ℕ} (hkL : k < 2 ^ L) {v : ℝ}
    (hv : v ∈ Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1))) :
    |dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v| ≤ dynD_M Γ K₁ K₂ K₃ R C := by
  set a := grid T L k
  set b := grid T L (k + 1)
  set i := S.r a ω
  set y := dynX x σ T L k ω with hy
  set ys := dynX x σ T L (k + 1) ω with hys
  have hbT : (b : ℝ) ≤ T := dynD_succ_le_of_lt hkL
  have haT : a ≤ T := by
    have : (a : ℝ) ≤ T := (dynD_grid_le_succ T L k).trans hbT
    exact_mod_cast this
  have hyR : ‖y‖ ≤ R := hR _ (min_le_right _ _)
  have hysR : ‖ys‖ ≤ R := hR _ (min_le_right _ _)
  have hv0 : 0 ≤ v := (NNReal.coe_nonneg a).trans hv.1.le
  have hvT : v.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 (hv.2.trans hbT)
  obtain ⟨-, -, c3, c4⟩ := hC i y a hyR haT
  have hG := dynD_G_bound Γ U i y a (fun j => (hC j y a hyR haT).1)
  have h2 := (hC i ys v.toNNReal hysR hvT).2.1
  have hK1 : 0 < K₁ := H.h21.1
  have hK3 : 0 < K₃ := H.h22.1
  have hR0 : (0 : ℝ) ≤ R := NNReal.coe_nonneg R
  have h3 : |(Set.Iic ((σ ω : ℝ))).indicator
      (fun v => Ux y i a (drift S f u τ x v.toNNReal ω)) v| ≤ C * ((K₁ + K₃) * R) := by
    by_cases hvs : v ∈ Set.Iic ((σ ω : ℝ))
    · rw [Set.indicator_of_mem hvs, ← Real.norm_eq_abs]
      have hv' : v.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hvs
      refine ((Ux y i a).le_opNorm _).trans ?_
      exact mul_le_mul c3 (dynD_drift_le H hR hv') (norm_nonneg _) hC0
    · rw [Set.indicator_of_notMem hvs]; simp; positivity
  have h4 : |(Set.Iic ((σ ω : ℝ))).indicator (fun v => (1 / 2) * ∑ c, Uxx y i a
      (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
      (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)) v| ≤ C * (K₂ ^ 2 * R ^ 2) := by
    by_cases hvs : v ∈ Set.Iic ((σ ω : ℝ))
    · rw [Set.indicator_of_mem hvs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hv' : v.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hvs
      have hq := (dynD_quad_bound (Uxx y i a)
        (fun c => g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)).trans
        (mul_le_mul c4 (dynD_gsum_le H hR hv') (Finset.sum_nonneg fun _ _ => by positivity) hC0)
      have : 0 ≤ C * (K₂ ^ 2 * R ^ 2) := by positivity
      linarith [abs_nonneg (∑ c, Uxx y i a (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
        (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c))]
    · rw [Set.indicator_of_notMem hvs]; simp; positivity
  unfold dynD_phi dynD_M
  have := abs_add_le (∑ j, Γ i j * U y j a + Ut ys i v.toNNReal + (Set.Iic ((σ ω : ℝ))).indicator
      (fun v => Ux y i a (drift S f u τ x v.toNNReal ω)) v)
    ((Set.Iic ((σ ω : ℝ))).indicator (fun v => (1 / 2) * ∑ c, Uxx y i a
      (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)
      (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c)) v)
  have := abs_add_le (∑ j, Γ i j * U y j a + Ut ys i v.toNNReal) ((Set.Iic ((σ ω : ℝ))).indicator
      (fun v => Ux y i a (drift S f u τ x v.toNNReal ω)) v)
  have := abs_add_le (∑ j, Γ i j * U y j a) (Ut ys i v.toNNReal)
  have : 0 ≤ C * (K₂ ^ 2 * R ^ 2) := by positivity
  nlinarith
theorem dynD_Z_le (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) (L : ℕ) (e : ℝ → ℝ)
    (he : IntegrableOn e (Set.Ioc 0 (T : ℝ))) (he0 : ∀ v, 0 ≤ e v)
    (hpq : IntegrableOn ((Set.Iio ((σ ω : ℝ))).indicator
      (fun v => p v.toNNReal ω - q v.toNNReal ω)) (Set.Ioc 0 (T : ℝ)))
    (hbd : ∀ k < 2 ^ L, grid T L k < σ ω → ∀ᵐ v ∂(volume.restrict
      (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1)))),
        dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v - (Set.Iio ((σ ω : ℝ))).indicator
          (fun v => p v.toNNReal ω - q v.toNNReal ω) v ≤ e v) :
    dynZ S f u g τ x₀ x U Ux Uxx σ T L ω ≤ (∫ v in Set.Ioc 0 (T : ℝ), (Set.Iio ((σ ω : ℝ))).indicator
          (fun v => p v.toNNReal ω - q v.toNNReal ω) v) + ∫ v in Set.Ioc 0 (T : ℝ), e v := by
  unfold dynZ
  rw [dynD_split_sum L _ hpq, dynD_split_sum L _ he, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkL := Finset.mem_range.1 hk
  have hsub : Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1)) ⊆ Set.Ioc 0 (T : ℝ) :=
    Set.Ioc_subset_Ioc (NNReal.coe_nonneg _) (dynD_succ_le_of_lt hkL)
  by_cases hk' : grid T L k < σ ω
  · rw [dynD_Zk_eq H hω hR hk', ← integral_add (hpq.mono_set hsub) (he.mono_set hsub)]
    refine integral_mono_ae (dynD_phi_int H hω hR L k)
      ((hpq.mono_set hsub).add (he.mono_set hsub)) ?_
    filter_upwards [hbd k hkL hk'] with v hv
    linarith
  · have hz : dynZk S f u g τ x₀ x U Ux Uxx σ T L k ω = 0 := by
      have h0 : dynChi σ T L k ω = 0 := by
        show (if grid T L k < σ ω then (1 : ℝ) else 0) = 0
        exact if_neg hk'
      simp only [dynZk, h0, zero_mul]
    have h1 : ∫ v in Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1)),
        (Set.Iio ((σ ω : ℝ))).indicator (fun v => p v.toNNReal ω - q v.toNNReal ω) v = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
      refine Set.indicator_of_notMem (fun hvs => hk' ?_) _
      have : ((grid T L k : ℝ≥0) : ℝ) < σ ω := hv.1.trans hvs
      exact_mod_cast this
    rw [hz, h1, zero_add]
    exact setIntegral_nonneg measurableSet_Ioc fun v _ => he0 v
theorem dynD_PQ {ω : Ω} (hσT : σ ω ≤ T)
    (hp : IntegrableOn (fun v : ℝ => p v.toNNReal ω) (Set.Ico 0 (σ ω : ℝ)))
    (hq : IntegrableOn (fun v : ℝ => q v.toNNReal ω) (Set.Ico 0 (σ ω : ℝ))) :
    dynPs p σ ω - dynPs q σ ω = ∫ v in Set.Ioc 0 (T : ℝ), (Set.Iio ((σ ω : ℝ))).indicator
          (fun v => p v.toNNReal ω - q v.toNNReal ω) v ∧
      IntegrableOn ((Set.Iio ((σ ω : ℝ))).indicator
        (fun v => p v.toNNReal ω - q v.toNNReal ω)) (Set.Ioc 0 (T : ℝ)) := by
  have hT : (σ ω : ℝ) ≤ T := by exact_mod_cast hσT
  have hset : Set.Ioc 0 (T : ℝ) ∩ Set.Iio (σ ω : ℝ) = Set.Ioo 0 (σ ω : ℝ) := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans hT⟩, h2⟩
  have hpq := hp.sub hq
  refine ⟨?_, ?_⟩
  · rw [setIntegral_indicator measurableSet_Iio, hset, ← integral_Ico_eq_integral_Ioo]
    unfold dynPs
    rw [integral_sub hp hq]
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, hset]
    exact hpq.mono_set Set.Ioo_subset_Ico_self
theorem dynD_pq_path (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0), ‖y‖ ≤ R → t ≤ T →
      |U y i t| ≤ C ∧ |Ut y i t| ≤ C ∧ ‖Ux y i t‖ ≤ C ∧ ‖Uxx y i t‖ ≤ C)
    {ω : Ω} (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) {Cp : ℝ} (hCp0 : 0 ≤ Cp)
    (hp : ∀ v < σ ω, p v ω ≤ Cp)
    (hpq : ∀ v < σ ω, LUs Γ S f u g τ x U Ut Ux Uxx v ω ≤ p v ω - q v ω) :
    IntegrableOn (fun v : ℝ => p v.toNNReal ω) (Set.Ico 0 (σ ω : ℝ)) ∧
      IntegrableOn (fun v : ℝ => q v.toNNReal ω) (Set.Ico 0 (σ ω : ℝ)) ∧
      |dynPs p σ ω| ≤ Cp * T ∧ |dynPs q σ ω| ≤ (Cp + dynD_M Γ K₁ K₂ K₃ R C) * T := by
  have hM0 : 0 ≤ dynD_M Γ K₁ K₂ K₃ R C := by
    unfold dynD_M
    have hK1 : 0 < K₁ := H.h21.1
    have hK3 : 0 < K₃ := H.h22.1
    have : 0 ≤ ∑ i, ∑ j, |Γ i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hmem : ∀ v ∈ Set.Ico 0 (σ ω : ℝ), v.toNNReal < σ ω := fun v hv =>
    (Real.toNNReal_lt_iff_lt_coe hv.1).2 hv.2
  have hpb : ∀ v ∈ Set.Ico 0 (σ ω : ℝ), ‖p v.toNNReal ω‖ ≤ Cp := fun v hv => by
    rw [Real.norm_eq_abs, abs_of_nonneg (H.hp0 _ _)]; exact hp _ (hmem v hv)
  have hqb : ∀ v ∈ Set.Ico 0 (σ ω : ℝ), ‖q v.toNNReal ω‖ ≤ Cp + dynD_M Γ K₁ K₂ K₃ R C := fun v hv => by
    rw [Real.norm_eq_abs, abs_of_nonneg (H.hq0 _ _)]
    have h1 := hpq _ (hmem v hv)
    have h2 := hp _ (hmem v hv)
    have h3 := dynD_LUs_bound H hC0 hC hR (hmem v hv).le
    have h4 := neg_abs_le (LUs Γ S f u g τ x U Ut Ux Uxx v.toNNReal ω)
    linarith
  have hpm : Measurable (fun v : ℝ => p v.toNNReal ω) :=
    H.hpm.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hqm : Measurable (fun v : ℝ => q v.toNNReal ω) :=
    H.hqm.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hfin : volume (Set.Ico 0 (σ ω : ℝ)) ≠ ⊤ := by simp [Real.volume_Ico]
  have hvol : volume.real (Set.Ico 0 (σ ω : ℝ)) ≤ T := by
    simp only [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
    exact_mod_cast H.hσT ω
  refine ⟨Measure.integrableOn_of_bounded hfin hpm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall hpb)),
    Measure.integrableOn_of_bounded hfin hqm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall hqb)), ?_, ?_⟩
  · rw [← Real.norm_eq_abs]; unfold dynPs
    refine (norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ico]) hpb).trans ?_
    exact mul_le_mul_of_nonneg_left hvol hCp0
  · rw [← Real.norm_eq_abs]; unfold dynPs
    refine (norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ico]) hqb).trans ?_
    exact mul_le_mul_of_nonneg_left hvol (by linarith)
theorem dynD_sigma_meas (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    Measurable σ :=
  measurable_of_Iic fun t => S.𝓕.le t _ (H.hσ t)
theorem dynD_Ps_sm (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {r : ℝ≥0 → Ω → ℝ} (hr : Measurable (fun z : ℝ≥0 × Ω => r z.1 z.2)) :
    StronglyMeasurable (dynPs r σ) := by
  have hσ := dynD_sigma_meas H
  have hset : MeasurableSet {z : Ω × ℝ | z.2 ∈ Set.Ico 0 (σ z.1 : ℝ)} := by
    have h1 : MeasurableSet {z : Ω × ℝ | 0 ≤ z.2} := measurableSet_le measurable_const measurable_snd
    have h2 : MeasurableSet {z : Ω × ℝ | z.2 < σ z.1} :=
      measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp (hσ.comp measurable_fst))
    exact h1.inter h2
  have hm : StronglyMeasurable (Function.uncurry fun (ω : Ω) (v : ℝ) =>
      (Set.Ico 0 (σ ω : ℝ)).indicator (fun v => r v.toNNReal ω) v) := by
    refine Measurable.stronglyMeasurable ?_
    have hf : Measurable (fun z : Ω × ℝ => r z.2.toNNReal z.1) :=
      hr.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)
    have : (Function.uncurry fun (ω : Ω) (v : ℝ) =>
        (Set.Ico 0 (σ ω : ℝ)).indicator (fun v => r v.toNNReal ω) v)
        = {z : Ω × ℝ | z.2 ∈ Set.Ico 0 (σ z.1 : ℝ)}.indicator (fun z => r z.2.toNNReal z.1) := by
      funext z; simp [Function.uncurry, Set.indicator_apply]
    rw [this]; exact hf.indicator hset
  have := hm.integral_prod_right (ν := (volume : Measure ℝ))
  have e : dynPs r σ = fun ω => ∫ v, (Set.Ico 0 (σ ω : ℝ)).indicator (fun v => r v.toNNReal ω) v := by
    funext ω; simp only [dynPs]; rw [integral_indicator measurableSet_Ico]
  rw [e]; exact this
noncomputable def dynD_W (Γ : Matrix (Fin N) (Fin N) ℝ) (K₁ K₂ K₃ : ℝ) (R : ℝ≥0) : ℝ :=
  (∑ i, ∑ j, |Γ i j|) + 1 + (K₁ + K₃) * R + K₂ ^ 2 * R ^ 2
theorem dynD_W_nonneg (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    0 ≤ dynD_W Γ K₁ K₂ K₃ R := by
  unfold dynD_W
  have hK1 : 0 < K₁ := H.h21.1
  have hK3 : 0 < K₃ := H.h22.1
  have : 0 ≤ ∑ i, ∑ j, |Γ i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity
theorem dynD_M_eq (Γ : Matrix (Fin N) (Fin N) ℝ) (K₁ K₂ K₃ : ℝ) (R : ℝ≥0) (C : ℝ) :
    dynD_M Γ K₁ K₂ K₃ R C = C * dynD_W Γ K₁ K₂ K₃ R := rfl
theorem dynD_fine (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {ω : Ω} (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) {L k : ℕ} {v : ℝ} (hv0 : 0 ≤ v)
    (hvσ : v ≤ σ ω) {η : ℝ} (hη : 0 ≤ η)
    (hr : S.r v.toNNReal ω = S.r (grid T L k) ω)
    (hU : ∀ j, |U (dynX x σ T L k ω) j (grid T L k) - U (x v.toNNReal ω) j v.toNNReal| ≤ η)
    (hUt : |Ut (dynX x σ T L (k + 1) ω) (S.r (grid T L k) ω) v.toNNReal
      - Ut (x v.toNNReal ω) (S.r (grid T L k) ω) v.toNNReal| ≤ η)
    (hUx : ‖Ux (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
      - Ux (x v.toNNReal ω) (S.r (grid T L k) ω) v.toNNReal‖ ≤ η)
    (hUxx : ‖Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
      - Uxx (x v.toNNReal ω) (S.r (grid T L k) ω) v.toNNReal‖ ≤ η) :
    |dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v - LUs Γ S f u g τ x U Ut Ux Uxx v.toNNReal ω|
      ≤ η * dynD_W Γ K₁ K₂ K₃ R := by
  set i := S.r (grid T L k) ω
  set y := dynX x σ T L k ω
  set ys := dynX x σ T L (k + 1) ω
  set a := grid T L k
  set w := v.toNNReal with hw
  set xv := x w ω
  have hv' : w ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hvσ
  have hmem : v ∈ Set.Iic ((σ ω : ℝ)) := hvσ
  have hF := dynD_drift_le H hR hv'
  have hg := dynD_gsum_le H hR hv'
  have hK1 : 0 < K₁ := H.h21.1
  have hK3 : 0 < K₃ := H.h22.1
  have hR0 : (0 : ℝ) ≤ R := NNReal.coe_nonneg R
  unfold dynD_phi LUs
  rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
  rw [hr]
  rw [hr] at hg
  have d1 : |∑ j, Γ i j * U y j a - ∑ j, Γ i j * U xv j w| ≤ (∑ i, ∑ j, |Γ i j|) * η := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact dynD_G_bound Γ (fun (_ : Unit) j (_ : ℝ≥0) => U y j a - U xv j w) i () 0 hU
  have d3 : |Ux y i a (drift S f u τ x w ω) - Ux xv i w (drift S f u τ x w ω)|
      ≤ η * ((K₁ + K₃) * R) := by
    rw [← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
    exact ((Ux y i a - Ux xv i w).le_opNorm _).trans (mul_le_mul hUx hF (norm_nonneg _) hη)
  have d4 : |(1 / 2) * ∑ c, Uxx y i a (g xv i w c) (g xv i w c)
      - (1 / 2) * ∑ c, Uxx xv i w (g xv i w c) (g xv i w c)| ≤ η * (K₂ ^ 2 * R ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have e : ∑ c, (Uxx y i a (g xv i w c) (g xv i w c) - Uxx xv i w (g xv i w c) (g xv i w c))
        = ∑ c, (Uxx y i a - Uxx xv i w) (g xv i w c) (g xv i w c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp
    rw [e]
    have hq := (dynD_quad_bound (Uxx y i a - Uxx xv i w) (fun c => g xv i w c)).trans
      (mul_le_mul hUxx hg (Finset.sum_nonneg fun _ _ => by positivity) hη)
    have : 0 ≤ η * (K₂ ^ 2 * R ^ 2) := by positivity
    linarith [abs_nonneg (∑ c, (Uxx y i a - Uxx xv i w) (g xv i w c) (g xv i w c))]
  unfold dynD_W
  have e : ∑ j, Γ i j * U y j a + Ut ys i w + Ux y i a (drift S f u τ x w ω)
      + (1 / 2) * ∑ c, Uxx y i a (g xv i w c) (g xv i w c)
      - (Ut xv i w + Ux xv i w (drift S f u τ x w ω)
        + (1 / 2) * ∑ c, Uxx xv i w (g xv i w c) (g xv i w c) + ∑ j, Γ i j * U xv j w)
      = (∑ j, Γ i j * U y j a - ∑ j, Γ i j * U xv j w) + (Ut ys i w - Ut xv i w)
        + (Ux y i a (drift S f u τ x w ω) - Ux xv i w (drift S f u τ x w ω))
        + ((1 / 2) * ∑ c, Uxx y i a (g xv i w c) (g xv i w c)
          - (1 / 2) * ∑ c, Uxx xv i w (g xv i w c) (g xv i w c)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le ((∑ j, Γ i j * U y j a - ∑ j, Γ i j * U xv j w) + (Ut ys i w - Ut xv i w))
    (Ux y i a (drift S f u τ x w ω) - Ux xv i w (drift S f u τ x w ω))
  have := abs_add_le (∑ j, Γ i j * U y j a - ∑ j, Γ i j * U xv j w) (Ut ys i w - Ut xv i w)
  nlinarith
theorem dynD_pt (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0), ‖y‖ ≤ R → t ≤ T →
      |U y i t| ≤ C ∧ |Ut y i t| ≤ C ∧ ‖Ux y i t‖ ≤ C ∧ ‖Uxx y i t‖ ≤ C)
    {ω : Ω} (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R)
    (hpq : ∀ v < σ ω, LUs Γ S f u g τ x U Ut Ux Uxx v ω ≤ p v ω - q v ω)
    {L k : ℕ} (hkL : k < 2 ^ L) {v : ℝ}
    (hv : v ∈ Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1))) :
    (dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v - (Set.Iio ((σ ω : ℝ))).indicator
        (fun v => p v.toNNReal ω - q v.toNNReal ω) v ≤ 2 * dynD_M Γ K₁ K₂ K₃ R C) ∧
    ((σ ω : ℝ) ≤ v → dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v - (Set.Iio ((σ ω : ℝ))).indicator
        (fun v => p v.toNNReal ω - q v.toNNReal ω) v ≤ dynD_M Γ K₁ K₂ K₃ R C) ∧
    (v < σ ω → dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v - (Set.Iio ((σ ω : ℝ))).indicator
        (fun v => p v.toNNReal ω - q v.toNNReal ω) v ≤
        |dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v - LUs Γ S f u g τ x U Ut Ux Uxx v.toNNReal ω|) := by
  have hφ := dynD_phi_bound H hC0 hC hR hkL hv
  have hM0 : 0 ≤ dynD_M Γ K₁ K₂ K₃ R C := le_trans (abs_nonneg _) hφ
  have hv0 : 0 ≤ v := (NNReal.coe_nonneg _).trans hv.1.le
  by_cases hvs : v < σ ω
  · have hmem : v ∈ Set.Iio ((σ ω : ℝ)) := hvs
    rw [Set.indicator_of_mem hmem]
    have hv' : v.toNNReal < σ ω := (Real.toNNReal_lt_iff_lt_coe hv0).2 hvs
    have h1 := hpq _ hv'
    have h2 := dynD_LUs_bound H hC0 hC hR hv'.le
    have h3 := le_abs_self (dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v
      - LUs Γ S f u g τ x U Ut Ux Uxx v.toNNReal ω)
    have h4 := le_abs_self (dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v)
    have h5 := neg_abs_le (LUs Γ S f u g τ x U Ut Ux Uxx v.toNNReal ω)
    refine ⟨by linarith, fun h => absurd h (not_le.2 hvs), fun _ => by linarith⟩
  · have hmem : v ∉ Set.Iio ((σ ω : ℝ)) := hvs
    rw [Set.indicator_of_notMem hmem, sub_zero]
    have h4 := le_abs_self (dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v)
    exact ⟨by linarith, fun _ => by linarith, fun h => absurd h hvs⟩
theorem dynD_e {T : ℝ≥0} {c0 c1 c2 : ℝ} (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) {B1 B2 : Set ℝ}
    (hB1 : MeasurableSet B1) (hB2 : MeasurableSet B2) (hB1f : volume B1 ≠ ⊤)
    (hB2f : volume B2 ≠ ⊤) :
    IntegrableOn (fun v => c0 + c1 * B1.indicator (fun _ => (1 : ℝ)) v
        + c2 * B2.indicator (fun _ => (1 : ℝ)) v) (Set.Ioc 0 (T : ℝ)) ∧
      (∀ v, 0 ≤ c0 + c1 * B1.indicator (fun _ => (1 : ℝ)) v + c2 * B2.indicator (fun _ => (1 : ℝ)) v) ∧
      ∫ v in Set.Ioc 0 (T : ℝ), (c0 + c1 * B1.indicator (fun _ => (1 : ℝ)) v
        + c2 * B2.indicator (fun _ => (1 : ℝ)) v) ≤ c0 * T + c1 * volume.real B1 + c2 * volume.real B2 := by
  have hfin : volume (Set.Ioc 0 (T : ℝ)) ≠ ⊤ := by simp [Real.volume_Ioc]
  have i0 : IntegrableOn (fun _ : ℝ => c0) (Set.Ioc 0 (T : ℝ)) := integrableOn_const hfin
  have j1 : IntegrableOn (B1.indicator fun _ => (1 : ℝ)) (Set.Ioc 0 (T : ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) hfin).indicator hB1
  have j2 : IntegrableOn (B2.indicator fun _ => (1 : ℝ)) (Set.Ioc 0 (T : ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) hfin).indicator hB2
  have i1 : IntegrableOn (fun v => c1 * B1.indicator (fun _ => (1 : ℝ)) v) (Set.Ioc 0 (T : ℝ)) :=
    Integrable.const_mul j1 c1
  have i2 : IntegrableOn (fun v => c2 * B2.indicator (fun _ => (1 : ℝ)) v) (Set.Ioc 0 (T : ℝ)) :=
    Integrable.const_mul j2 c2
  have hnn : ∀ (B : Set ℝ) v, 0 ≤ B.indicator (fun _ => (1 : ℝ)) v := fun B v =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) v
  refine ⟨(i0.add i1).add i2, fun v => by
    have := hnn B1 v; have := hnn B2 v; positivity, ?_⟩
  have e1 := integral_add (f := fun v => c0 + c1 * B1.indicator (fun _ => (1 : ℝ)) v)
    (μ := volume.restrict (Set.Ioc 0 (T : ℝ))) (i0.add i1) i2
  have e2 := integral_add (μ := volume.restrict (Set.Ioc 0 (T : ℝ))) i0 i1
  rw [e1, e2, integral_const_mul, integral_const_mul,
    integral_indicator_const _ hB1, integral_indicator_const _ hB2, setIntegral_const]
  simp only [smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  have r1 : ((volume.restrict (Set.Ioc 0 (T : ℝ))) B1).toReal ≤ (volume B1).toReal :=
    ENNReal.toReal_mono hB1f (Measure.restrict_apply_le _ _)
  have r2 : ((volume.restrict (Set.Ioc 0 (T : ℝ))) B2).toReal ≤ (volume B2).toReal :=
    ENNReal.toReal_mono hB2f (Measure.restrict_apply_le _ _)
  have := mul_le_mul_of_nonneg_left r1 h1
  have := mul_le_mul_of_nonneg_left r2 h2
  linarith
theorem dynD_dt_tendsto (T : ℝ≥0) : Tendsto (fun L => dynDt T L) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ => (T : ℝ) * (1 / 2) ^ L) atTop (𝓝 ((T : ℝ) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at h
  refine h.congr fun L => ?_
  unfold dynDt; push_cast; rw [one_div, inv_pow, div_eq_mul_inv]
theorem dynD_pw (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0), ‖y‖ ≤ R → t ≤ T →
      |U y i t| ≤ C ∧ |Ut y i t| ≤ C ∧ ‖Ux y i t‖ ≤ C ∧ ‖Uxx y i t‖ ≤ C)
    {Cp : ℝ} (hCp0 : 0 ≤ Cp) {ω : Ω} (hω : ω ∈ goodSet S f u τ x)
    (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) (hp : ∀ v < σ ω, p v ω ≤ Cp)
    (hpq : ∀ v < σ ω, LUs Γ S f u g τ x U Ut Ux Uxx v ω ≤ p v ω - q v ω)
    {K : ℕ} (hK : ∀ n, chg S.r T n ω ≤ K) :
    (∀ L, max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω - (dynPs p σ ω - dynPs q σ ω)) 0
        ≤ 2 * dynD_M Γ K₁ K₂ K₃ R C * T) ∧
      Tendsto (fun L => max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω
        - (dynPs p σ ω - dynPs q σ ω)) 0) atTop (𝓝 0) := by
  obtain ⟨hpI, hqI, -, -⟩ := dynD_pq_path H hC0 hC hR hCp0 hp hpq
  obtain ⟨hW, hind⟩ := dynD_PQ (H.hσT ω) hpI hqI
  set M := dynD_M Γ K₁ K₂ K₃ R C with hMdef
  have hW0 := dynD_W_nonneg H
  have hM0 : 0 ≤ M := mul_nonneg hC0 hW0
  have hT0 : (0 : ℝ) < T := by exact_mod_cast H.hT
  have key : ∀ (L : ℕ) (e : ℝ → ℝ), IntegrableOn e (Set.Ioc 0 (T : ℝ)) → (∀ v, 0 ≤ e v) →
      (∀ k < 2 ^ L, grid T L k < σ ω → ∀ᵐ v ∂(volume.restrict
        (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1)))),
          dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v - (Set.Iio ((σ ω : ℝ))).indicator
            (fun v => p v.toNNReal ω - q v.toNNReal ω) v ≤ e v) →
      max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω - (dynPs p σ ω - dynPs q σ ω)) 0
        ≤ ∫ v in Set.Ioc 0 (T : ℝ), e v := by
    intro L e he he0 hbd
    have h := dynD_Z_le H hω hR L e he he0 hind hbd
    rw [hW]
    exact max_le (by linarith) (setIntegral_nonneg measurableSet_Ioc fun v _ => he0 v)
  refine ⟨fun L => ?_, ?_⟩
  · have h := key L (fun _ => 2 * M) (integrableOn_const (by simp [Real.volume_Ioc]))
      (fun _ => by positivity) (fun k hk _ => ae_restrict_of_forall_mem measurableSet_Ioc
        fun v hv => (dynD_pt H hC0 hC hR hpq hk hv).1)
    rw [setIntegral_const, smul_eq_mul] at h
    simp only [Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg T)] at h
    linarith
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun L =>
    lt_of_lt_of_le ha (le_max_right _ _), fun ε' hε' => ?_⟩
  set W0 := dynD_W Γ K₁ K₂ K₃ R
  have hden : 0 < 4 * (W0 * T + 1) := by positivity
  set η' := ε' / (4 * (W0 * T + 1)) with hη'
  have hη'0 : 0 < η' := div_pos hε' hden
  have hηW : η' * W0 * T ≤ ε' / 4 := by
    rw [hη', div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
    nlinarith [mul_nonneg hW0 hT0.le]
  obtain ⟨δ, hδ, hUC⟩ := dynD_unif H.hU R T hη'0
  obtain ⟨δ₂, hδ₂, hpath⟩ := dynD_path_unif hω.1 T hδ
  have hev1 : ∀ᶠ L in atTop, dynDt T L < min δ δ₂ :=
    (dynD_dt_tendsto T).eventually (gt_mem_nhds (lt_min hδ hδ₂))
  have hev2 : ∀ᶠ L in atTop, (2 * M * K + M + 1) * dynDt T L < ε' / 2 := by
    have h := (dynD_dt_tendsto T).const_mul (2 * M * K + M + 1)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev1, hev2] with L hΔ hΔ2
  set Δ := dynDt T L with hΔdef
  have hΔ0 : 0 < Δ := dynD_dt_pos H.hT L
  set A : Set ℝ := {v : ℝ | v ∈ Set.Ico (0 : ℝ) T ∧
    S.r (gridL T L v.toNNReal) ω ≠ S.r v.toNNReal ω} with hA
  have hAvol : volume A ≤ ENNReal.ofReal (K * T / 2 ^ L) := gridL_mismatch S T H.hT ω K hK L
  have hKT : (K : ℝ) * T / 2 ^ L = K * Δ := by
    rw [hΔdef]; unfold dynDt; push_cast; ring
  rw [hKT] at hAvol
  set B1 := toMeasurable volume A
  set B2 := Set.Icc (σ ω : ℝ) (σ ω + Δ)
  have hB1f : volume B1 ≠ ⊤ := by
    rw [measure_toMeasurable]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAvol
  have hB2f : volume B2 ≠ ⊤ := by simp [B2, Real.volume_Icc]
  obtain ⟨he, he0, heI⟩ := dynD_e (T := T) (mul_nonneg hη'0.le hW0) (by positivity : 0 ≤ 2 * M) hM0
    (measurableSet_toMeasurable volume A) measurableSet_Icc hB1f hB2f
  have hbd : ∀ k < 2 ^ L, grid T L k < σ ω → ∀ᵐ v ∂(volume.restrict
      (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1)))),
        dynD_phi S f u g τ x U Ut Ux Uxx σ T L k ω v - (Set.Iio ((σ ω : ℝ))).indicator
          (fun v => p v.toNNReal ω - q v.toNNReal ω) v ≤
        η' * W0 + 2 * M * B1.indicator (fun _ => (1 : ℝ)) v + M * B2.indicator (fun _ => (1 : ℝ)) v := by
    intro k hk hk'
    have hne : ∀ᵐ v ∂(volume.restrict (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1)))),
        v ≠ ((grid T L (k + 1) : ℝ≥0) : ℝ) := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with v hv hvb
    have hvb' : v < ((grid T L (k + 1) : ℝ≥0) : ℝ) := lt_of_le_of_ne hv.2 hvb
    obtain ⟨d1, d2, d3⟩ := dynD_pt H hC0 hC hR hpq hk hv
    have hn1 : 0 ≤ B1.indicator (fun _ => (1 : ℝ)) v := Set.indicator_nonneg (fun _ _ => zero_le_one) v
    have hn2 : 0 ≤ B2.indicator (fun _ => (1 : ℝ)) v := Set.indicator_nonneg (fun _ _ => zero_le_one) v
    have hηW0 : 0 ≤ η' * W0 := mul_nonneg hη'0.le hW0
    have hbsucc := dynD_grid_succ T L k
    have hbT : ((grid T L (k + 1) : ℝ≥0) : ℝ) ≤ T := dynD_succ_le_of_lt hk
    have hak : ((grid T L k : ℝ≥0) : ℝ) < σ ω := by exact_mod_cast hk'
    have hv0 : 0 ≤ v := (NNReal.coe_nonneg _).trans hv.1.le
    by_cases hvs : (σ ω : ℝ) ≤ v
    · have hmem : v ∈ B2 := ⟨hvs, by rw [← hΔdef] at hbsucc; linarith⟩
      rw [Set.indicator_of_mem hmem]
      have := d2 hvs
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) hn1
      linarith
    · have hvs' : v < σ ω := not_le.1 hvs
      by_cases hr : S.r v.toNNReal ω = S.r (grid T L k) ω
      · refine (d3 hvs').trans ?_
        set a := grid T L k
        set w := v.toNNReal with hw
        have hwv : (w : ℝ) = v := Real.coe_toNNReal _ hv0
        have hwσ : w ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hvs'.le
        have hwT : w ≤ T := hwσ.trans (H.hσT ω)
        have haσ : a ≤ σ ω := hk'.le
        have haT : a ≤ T := haσ.trans (H.hσT ω)
        have hy : dynX x σ T L k ω = x a ω := by
          simp only [dynX]; exact congrArg (fun t => x t ω) (min_eq_left haσ)
        have hdat : dist a w < min δ δ₂ := by
          rw [NNReal.dist_eq, hwv, abs_sub_comm, abs_of_nonneg (by linarith [hv.1])]
          rw [← hΔdef] at hbsucc; linarith
        have hdy : dist (dynX x σ T L k ω) (x w ω) < δ := by
          rw [hy]; exact hpath a w haT hwT (hdat.trans_le (min_le_right _ _))
        have hdys : dist (dynX x σ T L (k + 1) ω) (x w ω) < δ := by
          refine hpath _ w ((min_le_right _ _).trans (H.hσT ω)) hwT ?_
          refine lt_of_le_of_lt ?_ (hΔ.trans_le (min_le_right _ _))
          rw [NNReal.dist_eq, hwv, NNReal.coe_min]
          rw [← hΔdef] at hbsucc
          rw [abs_le]; constructor
          · have : v ≤ min ((grid T L (k + 1) : ℝ≥0) : ℝ) (σ ω) := le_min hvb'.le hvs'.le
            linarith [hv.1]
          · have := min_le_left ((grid T L (k + 1) : ℝ≥0) : ℝ) (σ ω)
            linarith [hv.1]
        have hyR : ‖dynX x σ T L k ω‖ ≤ R := hR _ (min_le_right _ _)
        have hysR : ‖dynX x σ T L (k + 1) ω‖ ≤ R := hR _ (min_le_right _ _)
        have hxR : ‖x w ω‖ ≤ R := hR w hwσ
        have hda : dist a w < δ := hdat.trans_le (min_le_left _ _)
        have u1 := fun j => (hUC j _ _ a w hyR hxR haT hwT hdy hda).1
        have u2 := (hUC (S.r a ω) _ _ w w hysR hxR hwT hwT hdys (by simpa using hδ)).2.1
        have u3 := (hUC (S.r a ω) _ _ a w hyR hxR haT hwT hdy hda).2.2.1
        have u4 := (hUC (S.r a ω) _ _ a w hyR hxR haT hwT hdy hda).2.2.2
        have hf := dynD_fine H hR (L := L) (k := k) hv0 hvs'.le hη'0.le hr u1 u2 u3 u4
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) hn1
        have := mul_nonneg hM0 hn2
        linarith
      · have hmemA : v ∈ A := by
          refine ⟨⟨hv0, lt_of_lt_of_le hvb' hbT⟩, ?_⟩
          rw [dynD_gridL H.hT hv.1.le hvb']
          exact fun h => hr h.symm
        rw [Set.indicator_of_mem (subset_toMeasurable volume A hmemA)]
        have := mul_nonneg hM0 hn2
        linarith
  have hfin := key L _ he he0 hbd
  have hv1 : volume.real B1 ≤ K * Δ := by
    simp only [Measure.real, B1, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hAvol
  have hv2 : volume.real B2 = Δ := by
    simp only [Measure.real, B2, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.toReal_ofReal hΔ0.le]
  have h1 := mul_le_mul_of_nonneg_left hv1 (by positivity : (0 : ℝ) ≤ 2 * M)
  rw [hv2] at heI
  calc max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω - (dynPs p σ ω - dynPs q σ ω)) 0
      ≤ ∫ v in Set.Ioc 0 (T : ℝ), (η' * W0 + 2 * M * B1.indicator (fun _ => (1 : ℝ)) v
          + M * B2.indicator (fun _ => (1 : ℝ)) v) := hfin
    _ ≤ η' * W0 * T + 2 * M * volume.real B1 + M * Δ := heI
    _ < ε' := by linarith
theorem dynD_main (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∀ ε > 0, ∀ᶠ L in atTop, ∫ ω, dynZ S f u g τ x₀ x U Ux Uxx σ T L ω ∂P
      ≤ ∫ ω, (dynPs p σ ω - dynPs q σ ω) ∂P + ε := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := dynB_cbound H
  obtain ⟨Cp, hCp⟩ := H.hpb
  have hCp'0 : 0 ≤ max Cp 0 := le_max_right _ _
  have hM0 : 0 ≤ dynD_M Γ K₁ K₂ K₃ R C := mul_nonneg hC0 (dynD_W_nonneg H)
  have hgood : ∀ᵐ ω ∂P,
      (∀ L, max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω - (dynPs p σ ω - dynPs q σ ω)) 0
        ≤ 2 * dynD_M Γ K₁ K₂ K₃ R C * T) ∧
      Tendsto (fun L => max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω
        - (dynPs p σ ω - dynPs q σ ω)) 0) atTop (𝓝 0) ∧
      |dynPs p σ ω - dynPs q σ ω| ≤ max Cp 0 * T + (max Cp 0 + dynD_M Γ K₁ K₂ K₃ R C) * T := by
    filter_upwards [goodSet_ae H.hx, H.hR, hCp, H.hpq, chg_ae_bdd H.hΓ S T]
      with ω hω hR hp hpq hK'
    obtain ⟨K, hK⟩ := hK'
    have hp' : ∀ v < σ ω, p v ω ≤ max Cp 0 := fun v hv => (hp v hv).trans (le_max_left _ _)
    obtain ⟨h1, h2⟩ := dynD_pw H hC0 hC hCp'0 hω hR hp' hpq hK
    obtain ⟨-, -, h3, h4⟩ := dynD_pq_path H hC0 hC hR hCp'0 hp' hpq
    exact ⟨h1, h2, (abs_sub _ _).trans (add_le_add h3 h4)⟩
  have hZint : ∀ L, Integrable (fun ω => dynZ S f u g τ x₀ x U Ux Uxx σ T L ω) P := fun L =>
    integrable_finset_sum _ fun k _ => dynB_int_Zk H L k
  have hWm : AEStronglyMeasurable (fun ω => dynPs p σ ω - dynPs q σ ω) P :=
    ((dynD_Ps_sm H H.hpm).sub (dynD_Ps_sm H H.hqm)).aestronglyMeasurable
  have hWint : Integrable (fun ω => dynPs p σ ω - dynPs q σ ω) P := by
    refine Integrable.of_bound hWm (max Cp 0 * T + (max Cp 0 + dynD_M Γ K₁ K₂ K₃ R C) * T) ?_
    filter_upwards [hgood] with ω h
    rw [Real.norm_eq_abs]; exact h.2.2
  have hDint : ∀ L, Integrable (fun ω => max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω
      - (dynPs p σ ω - dynPs q σ ω)) 0) P := fun L => ((hZint L).sub hWint).pos_part
  have hDconv : Tendsto (fun L => ∫ ω, max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω
      - (dynPs p σ ω - dynPs q σ ω)) 0 ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun L ω => max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω
        - (dynPs p σ ω - dynPs q σ ω)) 0) (f := fun _ => 0)
      (fun _ => 2 * dynD_M Γ K₁ K₂ K₃ R C * T)
      (fun L => (hDint L).aestronglyMeasurable) (integrable_const _)
      (fun L => by
        filter_upwards [hgood] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact h.1 L)
      (by filter_upwards [hgood] with ω h; exact h.2.1)
    simpa using h
  filter_upwards [hDconv.eventually (gt_mem_nhds hε)] with L hL
  calc ∫ ω, dynZ S f u g τ x₀ x U Ux Uxx σ T L ω ∂P
      ≤ ∫ ω, ((dynPs p σ ω - dynPs q σ ω) + max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω
          - (dynPs p σ ω - dynPs q σ ω)) 0) ∂P := by
        refine integral_mono (hZint L) (hWint.add (hDint L)) fun ω => ?_
        have := le_max_left (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω
          - (dynPs p σ ω - dynPs q σ ω)) 0
        simp only
        linarith
    _ = ∫ ω, (dynPs p σ ω - dynPs q σ ω) ∂P + ∫ ω, max (dynZ S f u g τ x₀ x U Ux Uxx σ T L ω
          - (dynPs p σ ω - dynPs q σ ω)) 0 ∂P := integral_add hWint (hDint L)
    _ ≤ ∫ ω, (dynPs p σ ω - dynPs q σ ω) ∂P + ε := by linarith
end You2015.Asymp.Lib


