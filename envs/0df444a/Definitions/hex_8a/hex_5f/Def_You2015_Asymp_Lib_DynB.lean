-- Prove2me | Definitions.hex_8a.hex_5f.Def_You2015_Asymp_Lib_DynB
-- name    : You2015_Asymp_Lib_DynB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:25:08.798109+00:00
-- url     : https://prove2.me/theorems/8a5f7b90-c5ae-5e17-8403-c9f9c2e58ae1
-- title:
--   Support library for You et al. (2015): Dynkin telescoping — measurability and bounds
-- statement:
--   Measurability and boundedness facts for the dyadic telescoping proof of a stopped Dynkin inequality, for a hybrid SDE solution $x$ stopped at a stopping time $\sigma\le T$ before which $|x|\le R$:
--
--   1. the weights $\mathbf 1\{t_k<\sigma\}$, the stopped state and the stopped martingale part are $\mathcal F_{t_k}$-measurable;
--   2. $U,U_t,U_x,U_{xx}$ are uniformly bounded on $\{|y|\le R\}\times S\times[0,T]$;
--   3. the stopped martingale part is almost surely bounded;
--   4. the covariation integrals $\int_{t_k}^{t_{k+1}}\mathbf 1\{v\le\sigma\}\sum_c g^a_cg^b_c\,dv$ are measurable and of size $O(2^{-L})$;
--   5. all six per-step terms of the telescoping sum are integrable.
--
--   Used in the proof of Theorem 3.2 of You, Liu, Lu, Mao and Qiu (2015).
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_d5.hex_5b.Def_You2015_Asymp_Lib_DynA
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
theorem dynB_delta_le {τ : ℝ≥0} (hτ : 0 < τ) (t : ℝ≥0) : delta τ t ≤ t := by
  unfold delta
  have h := Nat.floor_le (a := t / τ) (by positivity)
  calc (⌊t / τ⌋₊ : ℝ≥0) * τ ≤ t / τ * τ := by gcongr
    _ = t := div_mul_cancel₀ t hτ.ne'
theorem dynB_sigma_meas (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    Measurable σ := by
  refine measurable_of_Iic fun t => ?_
  exact S.𝓕.le t _ (H.hσ t)
theorem dynB_grid_succ_le (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q)
    {L k : ℕ} {ω : Ω} (h : grid T L k < σ ω) : grid T L (k + 1) ≤ T := by
  have h1 : grid T L k < T := lt_of_lt_of_le h (H.hσT ω)
  have hT := H.hT
  have h2 : (k : ℝ≥0) < 2 ^ L := by
    unfold grid at h1
    rw [div_lt_iff₀ (by positivity)] at h1
    have : (k : ℝ≥0) * T < 2 ^ L * T := by simpa [mul_comm] using h1
    exact lt_of_mul_lt_mul_right this (le_of_lt hT)
  have h3 : k + 1 ≤ 2 ^ L := by exact_mod_cast h2
  unfold grid
  rw [div_le_iff₀ (by positivity)]
  have : ((k + 1 : ℕ) : ℝ≥0) ≤ 2 ^ L := by exact_mod_cast h3
  calc ((k + 1 : ℕ) : ℝ≥0) * T ≤ 2 ^ L * T := by gcongr
    _ = T * 2 ^ L := mul_comm _ _
theorem dynB_grid_sub (T : ℝ≥0) (L k : ℕ) :
    ((grid T L (k + 1) : ℝ≥0) : ℝ) - (grid T L k : ℝ≥0) = dynDt T L := by
  unfold grid dynDt; push_cast; ring
theorem dynB_grid_le_succ (T : ℝ≥0) (L k : ℕ) : grid T L k ≤ grid T L (k + 1) := by
  unfold grid; gcongr; simp
theorem dynB_cov_pt (h21 : Assumption21 f g K₁ K₂) (a b : Fin n) (v : ℝ≥0) (ω : Ω) :
    |∑ c, (g (x v ω) (S.r v ω) v c) a * (g (x v ω) (S.r v ω) v c) b|
      ≤ K₂ ^ 2 * ‖x v ω‖ ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (h21.2.2.2 (x v ω) (S.r v ω) v).2
  refine Finset.sum_le_sum fun c _ => ?_
  rw [abs_mul, sq]
  have ha := PiLp.norm_apply_le (g (x v ω) (S.r v ω) v c) a
  have hb := PiLp.norm_apply_le (g (x v ω) (S.r v ω) v c) b
  rw [Real.norm_eq_abs] at ha hb
  exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
theorem dynB_sm_chi (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) :
    StronglyMeasurable[S.𝓕 (grid T L k)] (dynChi σ T L k) := by
  have hs : MeasurableSet[S.𝓕 (grid T L k)] {ω | grid T L k < σ ω} := by
    have := (H.hσ (grid T L k)).compl
    convert this using 1; ext ω; simp
  exact StronglyMeasurable.ite hs stronglyMeasurable_const stronglyMeasurable_const
theorem dynB_sm_X (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) :
    StronglyMeasurable[S.𝓕 (grid T L k)] (dynX x σ T L k) := by
  have h := (H.hx.prog.stronglyAdapted_stoppedProcess (mart_isStoppingTime H.hσ)) (grid T L k)
  convert h using 1
  funext ω; rw [mart_stopped_apply]; rfl
theorem dynB_sm_M (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) :
    StronglyMeasurable[S.𝓕 (grid T L k)] (dynM S f u τ x₀ x σ T L k) := by
  have hp : IsStronglyProgressive S.𝓕 (martC S f u τ x₀ x) :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => martC_adapted H.hx t)
      (fun ω => martC_cont ω)
  have h := (hp.stronglyAdapted_stoppedProcess (mart_isStoppingTime H.hσ)) (grid T L k)
  convert h using 1
  funext ω; rw [mart_stopped_apply]; rfl
theorem dynB_cbound (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0), ‖y‖ ≤ R → t ≤ T →
      |U y i t| ≤ C ∧ |Ut y i t| ≤ C ∧ ‖Ux y i t‖ ≤ C ∧ ‖Uxx y i t‖ ≤ C := by
  set K : Set (EuclideanSpace ℝ (Fin n) × ℝ≥0) := Metric.closedBall 0 R ×ˢ Set.Icc 0 T
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have h1 : ∀ i, ∃ C, ∀ p ∈ K, ‖U p.1 i p.2‖ ≤ C := fun i =>
    hK.exists_bound_of_continuousOn (H.hU.cont_U i).continuousOn
  have h2 : ∀ i, ∃ C, ∀ p ∈ K, ‖Ut p.1 i p.2‖ ≤ C := fun i =>
    hK.exists_bound_of_continuousOn (H.hU.cont_Ut i).continuousOn
  have h3 : ∀ i, ∃ C, ∀ p ∈ K, ‖Ux p.1 i p.2‖ ≤ C := fun i =>
    hK.exists_bound_of_continuousOn (H.hU.cont_Ux i).continuousOn
  have h4 : ∀ i, ∃ C, ∀ p ∈ K, ‖Uxx p.1 i p.2‖ ≤ C := fun i => by
    have hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ≥0 => Uxx p.1 i p.2) K :=
      (H.hU.cont_Uxx i).continuousOn
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      (E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) hK hc
    exact ⟨C, fun p hp => hC p hp⟩
  choose C1 hC1 using h1
  choose C2 hC2 using h2
  choose C3 hC3 using h3
  choose C4 hC4 using h4
  refine ⟨∑ i, (|C1 i| + |C2 i| + |C3 i| + |C4 i|), by positivity, ?_⟩
  intro i y t hy ht
  have hp : (y, t) ∈ K := ⟨by simpa using hy, ⟨bot_le, ht⟩⟩
  have hle : |C1 i| + |C2 i| + |C3 i| + |C4 i| ≤ ∑ i, (|C1 i| + |C2 i| + |C3 i| + |C4 i|) :=
    Finset.single_le_sum (f := fun i => |C1 i| + |C2 i| + |C3 i| + |C4 i|)
      (fun j _ => by positivity) (Finset.mem_univ i)
  have a1 := (hC1 i _ hp).trans (le_abs_self _)
  have a2 := (hC2 i _ hp).trans (le_abs_self _)
  have a3 := (hC3 i _ hp).trans (le_abs_self _)
  have a4 := (hC4 i _ hp).trans (le_abs_self _)
  simp only [Real.norm_eq_abs] at a1 a2
  have b1 := abs_nonneg (C1 i); have b2 := abs_nonneg (C2 i)
  have b3 := abs_nonneg (C3 i); have b4 := abs_nonneg (C4 i)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem dynB_martC_bound (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂P, ∀ t ≤ σ ω, ‖martC S f u τ x₀ x t ω‖ ≤ B := by
  have hK1 : 0 < K₁ := H.h21.1
  have hK3 : 0 < K₃ := H.h22.1
  refine ⟨R + ‖x₀‖ + T * ((K₁ + K₃) * R), by positivity, ?_⟩
  filter_upwards [goodSet_ae H.hx, H.hR] with ω hω hR
  intro t ht
  have he := x_eq_martC (x₀ := x₀) hω t
  have hm : martC S f u τ x₀ x t ω
      = x t ω - x₀ - ∫ s in Set.Icc (0 : ℝ) t, drift S f u τ x s.toNNReal ω := by
    rw [he]; abel
  have hint : ‖∫ s in Set.Icc (0 : ℝ) t, drift S f u τ x s.toNNReal ω‖ ≤
      (K₁ + K₃) * R * volume.real (Set.Icc (0 : ℝ) t) := by
    refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun s hs => ?_
    have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    have h1 := hR _ (hs'.trans ht)
    have h2 := hR _ (((dynB_delta_le H.hτ _).trans hs').trans ht)
    calc ‖drift S f u τ x s.toNNReal ω‖
        ≤ K₁ * ‖x s.toNNReal ω‖ + K₃ * ‖x (delta τ s.toNNReal) ω‖ := drift_bound H.h21 H.h22 _ _
      _ ≤ K₁ * R + K₃ * R := by gcongr
      _ = (K₁ + K₃) * R := by ring
  have hvol : volume.real (Set.Icc (0 : ℝ) t) = t := by
    simp [Measure.real, Real.volume_Icc]
  rw [hvol] at hint
  have htT : (t : ℝ) ≤ T := by exact_mod_cast ht.trans (H.hσT ω)
  rw [hm]
  calc ‖x t ω - x₀ - ∫ s in Set.Icc (0 : ℝ) t, drift S f u τ x s.toNNReal ω‖
      ≤ ‖x t ω‖ + ‖x₀‖ + ‖∫ s in Set.Icc (0 : ℝ) t, drift S f u τ x s.toNNReal ω‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr; exact norm_sub_le _ _
    _ ≤ R + ‖x₀‖ + (K₁ + K₃) * R * t := by gcongr; exact hR t ht
    _ ≤ R + ‖x₀‖ + T * ((K₁ + K₃) * R) := by
        have : 0 ≤ (K₁ + K₃) * R := by positivity
        nlinarith
theorem dynB_Ito_sm (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ)
    (a b : Fin n) : StronglyMeasurable (fun ω => dynIto S g x σ T L k ω a b) := by
  set t1 := grid T L (k + 1) with ht1
  have hσm := dynB_sigma_meas H
  have hΨ : StronglyMeasurable (fun q : Ω × ℝ =>
      ∑ c, mart_psi S g x c a b (min q.2.toNNReal t1) q.1) :=
    Finset.stronglyMeasurable_fun_sum _ fun c _ => mart_prog_sm (mart_psi_prog H.hx c a b) t1
  have hset : MeasurableSet {q : Ω × ℝ | q.2 ≤ (σ q.1 : ℝ)} :=
    measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp (hσm.comp measurable_fst))
  have hF : StronglyMeasurable (fun q : Ω × ℝ =>
      if q.2 ≤ (σ q.1 : ℝ) then ∑ c, mart_psi S g x c a b (min q.2.toNNReal t1) q.1 else 0) :=
    StronglyMeasurable.ite hset hΨ stronglyMeasurable_const
  have hI := hF.integral_prod_right'
    (ν := volume.restrict (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) t1))
  have heq : (fun ω => dynIto S g x σ T L k ω a b) = fun ω =>
      ∫ v in Set.Ioc ((grid T L k : ℝ≥0) : ℝ) t1, (if v ≤ (σ ω : ℝ) then
        ∑ c, mart_psi S g x c a b (min v.toNNReal t1) ω else 0) := by
    funext ω
    unfold dynIto
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    simp only
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hv.2)]
    rfl
  rw [heq]; exact hI
theorem dynB_Ito (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) (a b : Fin n) :
    Integrable (fun ω => dynIto S g x σ T L k ω a b) P ∧
      ∀ᵐ ω ∂P, |dynIto S g x σ T L k ω a b| ≤ dynDt T L * K₂ ^ 2 * R ^ 2 := by
  set t1 := grid T L (k + 1) with ht1
  have hbd : ∀ᵐ ω ∂P, |dynIto S g x σ T L k ω a b| ≤ dynDt T L * K₂ ^ 2 * R ^ 2 := by
    filter_upwards [H.hR] with ω hR
    unfold dynIto
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := K₂ ^ 2 * R ^ 2)
      (s := Set.Ioc ((grid T L k : ℝ≥0) : ℝ) t1)
      (f := fun v : ℝ => if v ≤ (σ ω : ℝ) then ∑ c,
        (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) a
          * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) b else 0)
      measure_Ioc_lt_top (fun v hv => ?_)
    · rw [Real.norm_eq_abs] at hb
      have hvol : volume.real (Set.Ioc ((grid T L k : ℝ≥0) : ℝ) t1) = dynDt T L := by
        have hle : ((grid T L k : ℝ≥0) : ℝ) ≤ t1 := by exact_mod_cast dynB_grid_le_succ T L k
        rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        exact dynB_grid_sub T L k
      rw [hvol] at hb
      linarith
    · simp only
      split_ifs with hvσ
      · have hv0 : (0 : ℝ) ≤ v := le_trans (NNReal.coe_nonneg _) hv.1.le
        have hvs : v.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hvσ
        have hxR := hR _ hvs
        rw [Real.norm_eq_abs]
        refine (dynB_cov_pt H.h21 a b _ ω).trans ?_
        gcongr
      · simp; positivity
  refine ⟨Integrable.of_bound ?_ (dynDt T L * K₂ ^ 2 * R ^ 2) ?_, hbd⟩
  · exact (dynB_Ito_sm H L k a b).aestronglyMeasurable
  · filter_upwards [hbd] with ω h; rwa [Real.norm_eq_abs]
theorem dynB_meas_mode {ρ : Ω → Fin N} (hρ : Measurable ρ) {h : Fin N → Ω → ℝ}
    (hh : ∀ i, Measurable (h i)) : Measurable (fun ω => h (ρ ω) ω) := by
  have e : (fun ω => h (ρ ω) ω) = fun ω => ∑ i, if ρ ω = i then h i ω else 0 := by
    funext ω; simp
  rw [e]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_eq_fun hρ measurable_const) (hh i) measurable_const
theorem dynB_meas_U (hU : C21 U Ut Ux Uxx) {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : Measurable Y)
    {ρ : Ω → Fin N} (hρ : Measurable ρ) (t : ℝ≥0) :
    Measurable (fun ω => U (Y ω) (ρ ω) t) := by
  refine dynB_meas_mode (h := fun i ω => U (Y ω) i t) hρ fun i => ?_
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) => U y i t) :=
    (hU.cont_U i).comp (continuous_id.prodMk continuous_const)
  exact hc.measurable.comp hY
theorem dynB_meas_Ux (hU : C21 U Ut Ux Uxx) {Y V : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : Measurable Y) (hV : Measurable V) {ρ : Ω → Fin N} (hρ : Measurable ρ) (t : ℝ≥0) :
    Measurable (fun ω => Ux (Y ω) (ρ ω) t (V ω)) := by
  refine dynB_meas_mode (h := fun i ω => Ux (Y ω) i t (V ω)) hρ fun i => ?_
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      Ux z.1 i t) := (hU.cont_Ux i).comp (continuous_fst.prodMk continuous_const)
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      Ux z.1 i t z.2) := h1.clm_apply continuous_snd
  exact hc.measurable.comp (hY.prodMk hV)
theorem dynB_meas_Uxx (hU : C21 U Ut Ux Uxx) {Y V W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : Measurable Y) (hV : Measurable V) (hW : Measurable W) {ρ : Ω → Fin N}
    (hρ : Measurable ρ) (t : ℝ≥0) :
    Measurable (fun ω => Uxx (Y ω) (ρ ω) t (V ω) (W ω)) := by
  refine dynB_meas_mode (h := fun i ω => Uxx (Y ω) i t (V ω) (W ω)) hρ fun i => ?_
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => Uxx z.1 i t) :=
    (hU.cont_Uxx i).comp (continuous_fst.prodMk continuous_const)
  have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => Uxx z.1 i t z.2.1) :=
    h1.clm_apply continuous_snd.fst
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => Uxx z.1 i t z.2.1 z.2.2) :=
    h2.clm_apply continuous_snd.snd
  exact hc.measurable.comp (hY.prodMk (hV.prodMk hW))
theorem dynB_abs_sum_fin {M : ℕ} (F : Fin M → ℝ) {D : ℝ} (h : ∀ i, |F i| ≤ D) :
    |∑ i, F i| ≤ M * D := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |F i| ≤ ∑ _i : Fin M, D := Finset.sum_le_sum fun i _ => h i
    _ = M * D := by simp
theorem dynB_entry_le (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    |A i j| ≤ ∑ i, ∑ j, |A i j| := by
  calc |A i j| ≤ ∑ j, |A i j| :=
        Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, |A i j| :=
        Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
theorem dynB_clm1 {A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {C V : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hA : ‖A‖ ≤ C) (hv : ‖v‖ ≤ V) : |A v| ≤ C * V := by
  rw [← Real.norm_eq_abs]
  exact (A.le_opNorm v).trans (mul_le_mul hA hv (norm_nonneg _) ((norm_nonneg _).trans hA))
theorem dynB_clm2 {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {C V W : ℝ} {v w : EuclideanSpace ℝ (Fin n)}
    (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ W) : |A v w| ≤ C * V * W := by
  rw [← Real.norm_eq_abs]
  have h1 : ‖A v‖ ≤ C * V :=
    (A.le_opNorm v).trans (mul_le_mul hA hv (norm_nonneg _) hC)
  exact ((A v).le_opNorm w).trans (mul_le_mul h1 hw (norm_nonneg _) ((norm_nonneg _).trans h1))
theorem dynB_chi_mul {L k : ℕ} {ω : Ω} {E D : ℝ} (hD : 0 ≤ D)
    (h : grid T L k < σ ω → |E| ≤ D) : |dynChi σ T L k ω * E| ≤ D := by
  unfold dynChi
  split_ifs with hk
  · simpa using h hk
  · simpa using hD
theorem dynB_ite_abs (i j : Fin N) : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp
theorem dynB_dt_nonneg (T : ℝ≥0) (L : ℕ) : 0 ≤ dynDt T L := NNReal.coe_nonneg _
theorem dynB_single (a : Fin n) : ‖(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
  simp
theorem dynB_good (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      (∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0), ‖y‖ ≤ R → t ≤ T →
        |U y i t| ≤ C ∧ |Ut y i t| ≤ C ∧ ‖Ux y i t‖ ≤ C ∧ ‖Uxx y i t‖ ≤ C) ∧
      ∀ᵐ ω ∂P, ‖dynX x σ T L k ω‖ ≤ R ∧ ‖dynX x σ T L (k + 1) ω‖ ≤ R ∧
        ‖dynM S f u τ x₀ x σ T L k ω‖ ≤ B ∧ ‖dynM S f u τ x₀ x σ T L (k + 1) ω‖ ≤ B ∧
        ∀ a b, |dynIto S g x σ T L k ω a b| ≤ dynDt T L * K₂ ^ 2 * R ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := dynB_cbound H
  obtain ⟨B, hB0, hB⟩ := dynB_martC_bound H
  have hI : ∀ᵐ ω ∂P, ∀ a b, |dynIto S g x σ T L k ω a b| ≤ dynDt T L * K₂ ^ 2 * R ^ 2 := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b; exact (dynB_Ito H L k a b).2
  refine ⟨C, B, hC0, hB0, hC, ?_⟩
  filter_upwards [H.hR, hB, hI] with ω hR hBω hIω
  exact ⟨hR _ (min_le_right _ _), hR _ (min_le_right _ _), hBω _ (min_le_right _ _),
    hBω _ (min_le_right _ _), hIω⟩
theorem dynB_meas_basic (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) :
    Measurable (dynChi σ T L k) ∧ Measurable (dynX x σ T L k) ∧
      Measurable (dynM S f u τ x₀ x σ T L k) ∧ Measurable (S.r (grid T L k)) :=
  ⟨(dynB_sm_chi H L k).measurable.mono (S.𝓕.le _) le_rfl,
    (dynB_sm_X H L k).measurable.mono (S.𝓕.le _) le_rfl,
    (dynB_sm_M H L k).measurable.mono (S.𝓕.le _) le_rfl,
    (S.markov.adapted _).mono (S.𝓕.le _) le_rfl⟩
theorem dynB_int_A1 (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) : Integrable (dynA1 S x U σ T L k) P := by
  obtain ⟨C, B, hC0, hB0, hC, hae⟩ := dynB_good H L k
  obtain ⟨hχ, hX0, hM0, hr0⟩ := dynB_meas_basic H L k
  obtain ⟨-, hX1, hM1, hr1⟩ := dynB_meas_basic H L (k + 1)
  have hΔ := dynB_dt_nonneg T L
  set Eb := ∑ i, ∑ j, |NormedSpace.exp (dynDt T L • Γ) i j| with hEb
  have hEb0 : 0 ≤ Eb := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Integrable.of_bound ?_ (2 * C + N * ((Eb + 1) * C)) ?_
  · apply Measurable.aestronglyMeasurable
    unfold dynA1
    refine hχ.mul (((dynB_meas_U H.hU hX0 hr1 _).sub (dynB_meas_U H.hU hX0 hr0 _)).sub ?_)
    exact dynB_meas_mode (h := fun i ω => ∑ j, (NormedSpace.exp (dynDt T L • Γ) i j
        - (if i = j then 1 else 0)) * U (dynX x σ T L k ω) j (grid T L k)) hr0
      fun i => Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (dynB_meas_U H.hU hX0 measurable_const _)
  · filter_upwards [hae] with ω hω
    obtain ⟨hX0b, -, -, -, -⟩ := hω
    rw [Real.norm_eq_abs]
    unfold dynA1
    refine dynB_chi_mul (by positivity) fun hk => ?_
    have ht0 : grid T L k ≤ T := hk.le.trans (H.hσT ω)
    have a1 := (hC (S.r (grid T L (k + 1)) ω) _ _ hX0b ht0).1
    have a2 := (hC (S.r (grid T L k) ω) _ _ hX0b ht0).1
    have a3 : |∑ j, (NormedSpace.exp (dynDt T L • Γ) (S.r (grid T L k) ω) j
        - (if S.r (grid T L k) ω = j then 1 else 0)) * U (dynX x σ T L k ω) j (grid T L k)|
        ≤ N * ((Eb + 1) * C) := by
      refine dynB_abs_sum_fin _ fun j => ?_
      rw [abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans (add_le_add (dynB_entry_le _ _ _)
        (dynB_ite_abs _ _))) (hC j _ _ hX0b ht0).1 (abs_nonneg _) (by positivity)
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith
theorem dynB_int_A2 (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) : Integrable (dynA2 S f u τ x₀ x Ux σ T L k) P := by
  obtain ⟨C, B, hC0, hB0, hC, hae⟩ := dynB_good H L k
  obtain ⟨hχ, hX0, hM0, hr0⟩ := dynB_meas_basic H L k
  obtain ⟨-, hX1, hM1, hr1⟩ := dynB_meas_basic H L (k + 1)
  have hΔ := dynB_dt_nonneg T L
  refine Integrable.of_bound ?_ (C * (B + B)) ?_
  · apply Measurable.aestronglyMeasurable
    unfold dynA2
    exact hχ.mul (dynB_meas_Ux H.hU hX0 (hM1.sub hM0) hr0 _)
  · filter_upwards [hae] with ω hω
    obtain ⟨hX0b, -, hM0b, hM1b, -⟩ := hω
    rw [Real.norm_eq_abs]
    unfold dynA2
    refine dynB_chi_mul (by positivity) fun hk => ?_
    have ht0 : grid T L k ≤ T := hk.le.trans (H.hσT ω)
    exact dynB_clm1 (hC _ _ _ hX0b ht0).2.2.1 ((norm_sub_le _ _).trans (add_le_add hM1b hM0b))
theorem dynB_int_A3 (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) : Integrable (dynA3 S f u g τ x₀ x Uxx σ T L k) P := by
  obtain ⟨C, B, hC0, hB0, hC, hae⟩ := dynB_good H L k
  obtain ⟨hχ, hX0, hM0, hr0⟩ := dynB_meas_basic H L k
  obtain ⟨-, hX1, hM1, hr1⟩ := dynB_meas_basic H L (k + 1)
  have hΔ := dynB_dt_nonneg T L
  set I0 := dynDt T L * K₂ ^ 2 * R ^ 2 with hI0
  have hI00 : 0 ≤ I0 := by positivity
  refine Integrable.of_bound ?_ ((1 / 2) * (C * (B + B) * (B + B) + n * (n * (C * 1 * 1 * I0)))) ?_
  · apply Measurable.aestronglyMeasurable
    unfold dynA3
    refine hχ.mul (measurable_const.mul ((dynB_meas_Uxx H.hU hX0 (hM1.sub hM0) (hM1.sub hM0) hr0 _).sub
      (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        (dynB_meas_Uxx H.hU hX0 measurable_const measurable_const hr0 _).mul
          (dynB_Ito_sm H L k a b).measurable)))
  · filter_upwards [hae] with ω hω
    obtain ⟨hX0b, -, hM0b, hM1b, hIb⟩ := hω
    rw [Real.norm_eq_abs]
    unfold dynA3
    refine dynB_chi_mul (by positivity) fun hk => ?_
    have ht0 : grid T L k ≤ T := hk.le.trans (H.hσT ω)
    have hUxx := (hC (S.r (grid T L k) ω) _ _ hX0b ht0).2.2.2
    have hdM := (norm_sub_le (dynM S f u τ x₀ x σ T L (k + 1) ω) (dynM S f u τ x₀ x σ T L k ω)).trans
      (add_le_add hM1b hM0b)
    have a1 := dynB_clm2 hC0 hUxx hdM hdM
    have a2 : |∑ a, ∑ b, Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) * dynIto S g x σ T L k ω a b|
        ≤ n * (n * (C * 1 * 1 * I0)) := by
      refine dynB_abs_sum_fin _ fun a => dynB_abs_sum_fin _ fun b => ?_
      rw [abs_mul]
      exact mul_le_mul (dynB_clm2 hC0 hUxx (dynB_single a) (dynB_single b)) (hIb a b) (abs_nonneg _)
        (by positivity)
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith
theorem dynB_int_Zk (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) :
    Integrable (dynZk S f u g τ x₀ x U Ux Uxx σ T L k) P := by
  obtain ⟨C, B, hC0, hB0, hC, hae⟩ := dynB_good H L k
  obtain ⟨hχ, hX0, hM0, hr0⟩ := dynB_meas_basic H L k
  obtain ⟨-, hX1, hM1, hr1⟩ := dynB_meas_basic H L (k + 1)
  have hΔ := dynB_dt_nonneg T L
  set I0 := dynDt T L * K₂ ^ 2 * R ^ 2 with hI0
  have hI00 : 0 ≤ I0 := by positivity
  set Gb := ∑ i, ∑ j, |Γ i j| with hGb
  have hGb0 : 0 ≤ Gb := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Integrable.of_bound ?_ (dynDt T L * (N * (Gb * C)) + 2 * C + C * ((R + R) + (B + B))
    + (1 / 2) * (n * (n * (C * 1 * 1 * I0)))) ?_
  · apply Measurable.aestronglyMeasurable
    unfold dynZk
    refine hχ.mul ((((measurable_const.mul ?_).add ((dynB_meas_U H.hU hX1 hr0 _).sub
      (dynB_meas_U H.hU hX1 hr0 _))).add
      (dynB_meas_Ux H.hU hX0 ((hX1.sub hX0).sub (hM1.sub hM0)) hr0 _)).add
      (measurable_const.mul (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        (dynB_meas_Uxx H.hU hX0 measurable_const measurable_const hr0 _).mul
          (dynB_Ito_sm H L k a b).measurable)))
    exact dynB_meas_mode (h := fun i ω => ∑ j, Γ i j * U (dynX x σ T L k ω) j (grid T L k)) hr0
      fun i => Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (dynB_meas_U H.hU hX0 measurable_const _)
  · filter_upwards [hae] with ω hω
    obtain ⟨hX0b, hX1b, hM0b, hM1b, hIb⟩ := hω
    rw [Real.norm_eq_abs]
    unfold dynZk
    refine dynB_chi_mul (by positivity) fun hk => ?_
    have ht0 : grid T L k ≤ T := hk.le.trans (H.hσT ω)
    have ht1 : grid T L (k + 1) ≤ T := dynB_grid_succ_le H hk
    have hUxx := (hC (S.r (grid T L k) ω) _ _ hX0b ht0).2.2.2
    have a1 : |dynDt T L * ∑ j, Γ (S.r (grid T L k) ω) j * U (dynX x σ T L k ω) j (grid T L k)|
        ≤ dynDt T L * (N * (Gb * C)) := by
      rw [abs_mul, abs_of_nonneg hΔ]
      refine mul_le_mul_of_nonneg_left (dynB_abs_sum_fin _ fun j => ?_) hΔ
      rw [abs_mul]
      exact mul_le_mul (dynB_entry_le _ _ _) (hC j _ _ hX0b ht0).1 (abs_nonneg _) hGb0
    have a2 := (hC (S.r (grid T L k) ω) _ _ hX1b ht1).1
    have a3 := (hC (S.r (grid T L k) ω) _ _ hX1b ht0).1
    have a4 := dynB_clm1 (hC (S.r (grid T L k) ω) _ _ hX0b ht0).2.2.1
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hX1b hX0b))
        ((norm_sub_le _ _).trans (add_le_add hM1b hM0b))))
    have a5 : |∑ a, ∑ b, Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) * dynIto S g x σ T L k ω a b|
        ≤ n * (n * (C * 1 * 1 * I0)) := by
      refine dynB_abs_sum_fin _ fun a => dynB_abs_sum_fin _ fun b => ?_
      rw [abs_mul]
      exact mul_le_mul (dynB_clm2 hC0 hUxx (dynB_single a) (dynB_single b)) (hIb a b)
        (abs_nonneg _) (by positivity)
    rw [abs_le] at a1 a2 a3 a4 a5 ⊢
    constructor <;> linarith
theorem dynB_int_WJk (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) : Integrable (dynWJk S x U σ T L k) P := by
  obtain ⟨C, B, hC0, hB0, hC, hae⟩ := dynB_good H L k
  obtain ⟨hχ, hX0, hM0, hr0⟩ := dynB_meas_basic H L k
  obtain ⟨-, hX1, hM1, hr1⟩ := dynB_meas_basic H L (k + 1)
  have hΔ := dynB_dt_nonneg T L
  set Eb := ∑ i, ∑ j, |NormedSpace.exp (dynDt T L • Γ) i j| with hEb
  have hEb0 : 0 ≤ Eb := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Gb := ∑ i, ∑ j, |Γ i j| with hGb
  have hGb0 : 0 ≤ Gb := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Integrable.of_bound ?_ (N * ((Eb + 1 + dynDt T L * Gb) * C) + 4 * C) ?_
  · apply Measurable.aestronglyMeasurable
    unfold dynWJk
    refine hχ.mul (Measurable.add ?_ ((((dynB_meas_U H.hU hX1 hr1 _).sub
      (dynB_meas_U H.hU hX0 hr1 _)).sub (dynB_meas_U H.hU hX1 hr0 _)).add
      (dynB_meas_U H.hU hX0 hr0 _)))
    exact dynB_meas_mode (h := fun i ω => ∑ j, (NormedSpace.exp (dynDt T L • Γ) i j
        - (if i = j then 1 else 0) - dynDt T L * Γ i j) * U (dynX x σ T L k ω) j (grid T L k)) hr0
      fun i => Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (dynB_meas_U H.hU hX0 measurable_const _)
  · filter_upwards [hae] with ω hω
    obtain ⟨hX0b, hX1b, -, -, -⟩ := hω
    rw [Real.norm_eq_abs]
    unfold dynWJk
    refine dynB_chi_mul (by positivity) fun hk => ?_
    have ht0 : grid T L k ≤ T := hk.le.trans (H.hσT ω)
    have ht1 : grid T L (k + 1) ≤ T := dynB_grid_succ_le H hk
    have a1 : |∑ j, (NormedSpace.exp (dynDt T L • Γ) (S.r (grid T L k) ω) j
          - (if S.r (grid T L k) ω = j then 1 else 0) - dynDt T L * Γ (S.r (grid T L k) ω) j)
          * U (dynX x σ T L k ω) j (grid T L k)|
        ≤ N * ((Eb + 1 + dynDt T L * Gb) * C) := by
      refine dynB_abs_sum_fin _ fun j => ?_
      rw [abs_mul]
      have e1 := dynB_entry_le (NormedSpace.exp (dynDt T L • Γ)) (S.r (grid T L k) ω) j
      have e2 := dynB_ite_abs (S.r (grid T L k) ω) j
      have e3 : |dynDt T L * Γ (S.r (grid T L k) ω) j| ≤ dynDt T L * Gb := by
        rw [abs_mul, abs_of_nonneg hΔ]
        exact mul_le_mul_of_nonneg_left (dynB_entry_le _ _ _) hΔ
      have e4 : |NormedSpace.exp (dynDt T L • Γ) (S.r (grid T L k) ω) j
          - (if S.r (grid T L k) ω = j then 1 else 0) - dynDt T L * Γ (S.r (grid T L k) ω) j|
          ≤ Eb + 1 + dynDt T L * Gb := by
        rw [abs_le] at e1 e2 e3 ⊢; constructor <;> linarith
      exact mul_le_mul e4 (hC j _ _ hX0b ht0).1 (abs_nonneg _) (by positivity)
    have a2 := (hC (S.r (grid T L (k + 1)) ω) _ _ hX1b ht1).1
    have a3 := (hC (S.r (grid T L (k + 1)) ω) _ _ hX0b ht0).1
    have a4 := (hC (S.r (grid T L k) ω) _ _ hX1b ht1).1
    have a5 := (hC (S.r (grid T L k) ω) _ _ hX0b ht0).1
    rw [abs_le] at a1 a2 a3 a4 a5 ⊢
    constructor <;> linarith
theorem dynB_int_WRk (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) :
    Integrable (dynWRk S f u τ x₀ x U Ux Uxx σ T L k) P := by
  obtain ⟨C, B, hC0, hB0, hC, hae⟩ := dynB_good H L k
  obtain ⟨hχ, hX0, hM0, hr0⟩ := dynB_meas_basic H L k
  obtain ⟨-, hX1, hM1, hr1⟩ := dynB_meas_basic H L (k + 1)
  have hΔ := dynB_dt_nonneg T L
  refine Integrable.of_bound ?_ ((1 / 2) * (C * (R + R) * (R + R) + C * (B + B) * (B + B))
    + (2 * C + C * (R + R) + (1 / 2) * (C * (R + R) * (R + R)))) ?_
  · apply Measurable.aestronglyMeasurable
    unfold dynWRk
    exact hχ.mul ((measurable_const.mul
      ((dynB_meas_Uxx H.hU hX0 (hX1.sub hX0) (hX1.sub hX0) hr0 _).sub
        (dynB_meas_Uxx H.hU hX0 (hM1.sub hM0) (hM1.sub hM0) hr0 _))).add
      ((((dynB_meas_U H.hU hX1 hr0 _).sub (dynB_meas_U H.hU hX0 hr0 _)).sub
        (dynB_meas_Ux H.hU hX0 (hX1.sub hX0) hr0 _)).sub
        (measurable_const.mul (dynB_meas_Uxx H.hU hX0 (hX1.sub hX0) (hX1.sub hX0) hr0 _))))
  · filter_upwards [hae] with ω hω
    obtain ⟨hX0b, hX1b, hM0b, hM1b, -⟩ := hω
    rw [Real.norm_eq_abs]
    unfold dynWRk
    refine dynB_chi_mul (by positivity) fun hk => ?_
    have ht0 : grid T L k ≤ T := hk.le.trans (H.hσT ω)
    have hc := hC (S.r (grid T L k) ω) _ _ hX0b ht0
    have hdX := (norm_sub_le (dynX x σ T L (k + 1) ω) (dynX x σ T L k ω)).trans
      (add_le_add hX1b hX0b)
    have hdM := (norm_sub_le (dynM S f u τ x₀ x σ T L (k + 1) ω)
      (dynM S f u τ x₀ x σ T L k ω)).trans (add_le_add hM1b hM0b)
    have a1 := dynB_clm2 hC0 hc.2.2.2 hdX hdX
    have a2 := dynB_clm2 hC0 hc.2.2.2 hdM hdM
    have a3 := (hC (S.r (grid T L k) ω) _ _ hX1b ht0).1
    have a4 := hc.1
    have a5 := dynB_clm1 hc.2.2.1 hdX
    rw [abs_le] at a1 a2 a3 a4 a5 ⊢
    constructor <;> linarith
end You2015.Asymp.Lib


