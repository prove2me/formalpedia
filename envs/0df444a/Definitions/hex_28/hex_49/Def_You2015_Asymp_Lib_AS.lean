-- Prove2me | Definitions.hex_28.hex_49.Def_You2015_Asymp_Lib_AS
-- name    : You2015_Asymp_Lib_AS
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:56.962294+00:00
-- url     : https://prove2.me/theorems/28498bb8-dd36-5c4f-90a5-408ae586c804
-- title:
--   Support library for You et al. (2015): almost sure convergence from $H_\infty$ stability
-- statement:
--   For a solution $x$ of the sampled-data hybrid SDE of You, Liu, Lu, Mao and Qiu (2015), with $0<\tau\le 1/(4K_3)$ and under the linear growth conditions (Assumptions 2.1 and 2.2): if
--   $$\int_0^\infty\mathbb E|x(s)|^2\,ds<\infty,$$
--   then $\lim_{t\to\infty}x(t)=0$ almost surely.
--
--   The proof shows $\int_0^\infty|x|^2<\infty$ and $\int_0^\infty|x(\delta_s)|^2<\infty$ almost surely. Doob maximal inequality with Borel–Cantelli makes the oscillations of the martingale part over $[j,j+2]$ tend to $0$, and a pathwise averaging bound then forces $x(t)\to0$. This is the final step of Theorem 3.1 (almost sure asymptotic stability).
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_2d.hex_e1.Def_You2015_Asymp_Lib_Samp
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace You2015.Asymp.Lib
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
theorem as_prog_meas {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStronglyProgressive 𝓕 X) :
    Measurable (fun q : ℝ≥0 × Ω => X q.1 q.2) := by
  have hg : ∀ k : ℕ, StronglyMeasurable (fun q : ℝ≥0 × Ω => X (min q.1 k) q.2) := by
    intro k
    have h := hX (k : ℝ≥0)
    let φ : ℝ≥0 × Ω → Set.Iic (k : ℝ≥0) × Ω :=
      fun q => (⟨min q.1 k, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
    have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 k)) φ := by
      apply Measurable.prodMk
      · exact (measurable_fst.min measurable_const).subtype_mk
      · exact measurable_snd.mono le_rfl (𝓕.le k)
    exact h.comp_measurable hφ
  have hlim : Tendsto (fun k : ℕ => fun q : ℝ≥0 × Ω => X (min q.1 k) q.2) atTop
      (𝓝 fun q => X q.1 q.2) := by
    rw [tendsto_pi_nhds]
    intro q
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop ⌈q.1⌉₊] with k hk
    rw [min_eq_left]
    exact (Nat.le_ceil q.1).trans (by exact_mod_cast hk)
  exact (stronglyMeasurable_of_tendsto _ hg hlim).measurable
theorem as_delta_meas (τ : ℝ≥0) : Measurable (delta τ) := by
  unfold delta
  exact ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0))).comp
    (measurable_id.div_const τ).nat_floor).mul_const τ
theorem as_tsum_Ico (f : ℝ → ℝ≥0∞) :
    ∑' k : ℕ, ∫⁻ v in Set.Ico (k : ℝ) (k + 1), f v = ∫⁻ v in Set.Ici (0 : ℝ), f v := by
  have hU : (⋃ k : ℕ, Set.Ico (k : ℝ) (k + 1)) = Set.Ici 0 := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
    constructor
    · rintro ⟨k, hk, -⟩; exact (Nat.cast_nonneg k).trans hk
    · intro hv; exact ⟨⌊v⌋₊, Nat.floor_le hv, Nat.lt_floor_add_one v⟩
  rw [← hU, lintegral_iUnion (fun k => measurableSet_Ico)]
  intro i j hij
  rw [Function.onFun, Set.Ico_disjoint_Ico]
  rcases lt_or_gt_of_ne hij with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact (min_le_left _ _).trans (this.trans (le_max_right _ _))
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact (min_le_right _ _).trans (this.trans (le_max_left _ _))
theorem as_Icc_le (f : ℝ → ℝ≥0∞) (j : ℕ) :
    ∫⁻ v in Set.Icc (j : ℝ) (j + 2), f v ≤
      (∫⁻ v in Set.Ico (j : ℝ) (j + 1), f v)
        + ∫⁻ v in Set.Ico ((j + 1 : ℕ) : ℝ) ((j + 1 : ℕ) + 1), f v := by
  have h1 : Set.Ico (j : ℝ) (j + 1) ∪ Set.Ico ((j + 1 : ℕ) : ℝ) ((j + 1 : ℕ) + 1)
      = Set.Ico (j : ℝ) (j + 2) := by
    push_cast
    rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
    exact Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)
  rw [setLIntegral_congr (Ico_ae_eq_Icc (a := (j : ℝ)) (b := j + 2)).symm, ← h1]
  exact lintegral_union_le _ _ _
theorem as_tsum_shift (y : ℕ → ℝ≥0∞) : ∑' j, (y j + y (j + 1)) ≤ 2 * ∑' j, y j := by
  rw [ENNReal.tsum_add, two_mul]
  exact add_le_add le_rfl
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun j => j + 1) (add_left_injective 1) y)
theorem as_holder {s : Set ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in s, f v ≤ (∫⁻ v in s, f v ^ 2) ^ (1 / 2 : ℝ) * (volume s) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) Real.HolderConjugate.two_two
    hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul] at h
  simp only [ENNReal.rpow_two] at h
  exact h
theorem as_sqrt_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b) : a ≤ b ^ (1 / 2 : ℝ) := by
  calc a = (a ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ b ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
theorem as_le_iSup_rat (φ : ℝ → ℝ≥0∞) (hφ : Continuous φ) {a b : ℝ} (hab : a < b) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : φ t ≤ ⨆ q : ℚ, ⨆ (_ : a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b), φ q := by
  set c := ⨆ q : ℚ, ⨆ (_ : a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b), φ q
  have hC : IsClosed {s : ℝ | φ s ≤ c} := isClosed_le hφ continuous_const
  have hsub : Set.Ioo a b ∩ Set.range ((↑) : ℚ → ℝ) ⊆ {s | φ s ≤ c} := by
    rintro s ⟨hs, q, rfl⟩
    exact le_iSup₂ (f := fun (q : ℚ) (_ : a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b) => φ q) q ⟨hs.1.le, hs.2.le⟩
  have h1 : Set.Ioo a b ⊆ closure (Set.Ioo a b ∩ Set.range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
  have h2 : Set.Icc a b ⊆ {s | φ s ≤ c} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (h1.trans (closure_minimal hsub hC)) hC
  exact h2 ht
theorem as_sq_add (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]
theorem as_ofReal_mul_le (K r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (K * r) ≤ ENNReal.ofReal K * ENNReal.ofReal r := by
  rcases le_or_gt 0 K with hK | hK
  · rw [ENNReal.ofReal_mul hK]
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hK.le hr)]
    exact bot_le
theorem as_Icc_tendsto (f : ℝ → ℝ≥0∞) (hf : ∫⁻ v in Set.Ici (0 : ℝ), f v ≠ ⊤) :
    Tendsto (fun j : ℕ => ∫⁻ v in Set.Icc (j : ℝ) (j + 2), f v) atTop (𝓝 0) := by
  have hy : Tendsto (fun k : ℕ => ∫⁻ v in Set.Ico (k : ℝ) (k + 1), f v) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top (by rw [as_tsum_Ico]; exact hf)
  have h2 := hy.add (hy.comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => bot_le) (fun j => as_Icc_le f j)
theorem as_tsum_Icc (f : ℝ → ℝ≥0∞) :
    ∑' j : ℕ, ∫⁻ v in Set.Icc (j : ℝ) (j + 2), f v ≤ 2 * ∫⁻ v in Set.Ici (0 : ℝ), f v :=
  (ENNReal.tsum_le_tsum (as_Icc_le f)).trans
    ((as_tsum_shift (fun k : ℕ => ∫⁻ v in Set.Ico (k : ℝ) (k + 1), f v)).trans
      (by rw [as_tsum_Ico]))
theorem as_sqrt_tendsto {y : ℕ → ℝ≥0∞} (h : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun j => y j ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
  have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
theorem as_cmul_tendsto {y : ℕ → ℝ≥0∞} (h : Tendsto y atTop (𝓝 0)) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Tendsto (fun j => c * y j) atTop (𝓝 0) := by
  have := ENNReal.Tendsto.const_mul h (Or.inr hc)
  rwa [mul_zero] at this
section AS
variable {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
  {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
  {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
  {K₁ K₂ K₃ : ℝ} {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
  {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
theorem as_W_meas (hx : IsSol S f u g τ x₀ x J) (j : ℕ) :
    Measurable (fun ω => ⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
      ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2) := by
  have hm : ∀ t, Measurable (martC S f u τ x₀ x t) := fun t =>
    ((martC_adapted hx t).mono (S.𝓕.le t)).measurable
  exact Measurable.iSup fun q => Measurable.iSup_Prop _ (((hm _).sub (hm _)).enorm.pow_const 2)
omit [IsProbabilityMeasure P] in
theorem as_W_le (j : ℕ) (ω : Ω) :
    (⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
      ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2) ≤
    ⨆ t ∈ Set.Icc (j : ℝ≥0) ((j : ℝ≥0) + 2),
      ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2 := by
  refine iSup₂_le fun q hq => ?_
  have h0 : (0 : ℝ) ≤ q := (Nat.cast_nonneg j).trans hq.1
  have hmem : (q : ℝ).toNNReal ∈ Set.Icc (j : ℝ≥0) ((j : ℝ≥0) + 2) := by
    constructor
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; simpa using hq.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; simpa using hq.2
  exact le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ∈ Set.Icc (j : ℝ≥0) ((j : ℝ≥0) + 2)) =>
    ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2) _ hmem
theorem as_g_le (h21 : Assumption21 f g K₁ K₂) (s : ℝ≥0) (ω : Ω) :
    ∑ k, ‖g (x s ω) (S.r s ω) s k‖ₑ ^ 2 ≤ ENNReal.ofReal (K₂ ^ 2) * ‖x s ω‖ₑ ^ 2 := by
  have key : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ₑ ^ 2 = ENNReal.ofReal (‖y‖ ^ 2) := fun y => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [key]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (diff_bound (S := S) h21 s ω)
theorem as_W_int (hx : IsSol S f u g τ x₀ x J) (h21 : Assumption21 f g K₁ K₂) (j : ℕ) :
    ∫⁻ ω, (⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
      ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2) ∂P ≤
    4 * (ENNReal.ofReal (K₂ ^ 2) *
      ∫⁻ ω, (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2) ∂P) := by
  have hab : (j : ℝ≥0) ≤ (j : ℝ≥0) + 2 := le_self_add
  refine (lintegral_mono (fun ω => as_W_le (S := S) (f := f) (u := u) (τ := τ) (x₀ := x₀)
    (x := x) j ω)).trans ?_
  refine (martC_maximal hx hab).trans ?_
  rw [martC_isometry hx hab]
  gcongr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have e1 : ((j : ℝ≥0) : ℝ) = j := by simp
  have e2 : (((j : ℝ≥0) + 2 : ℝ≥0) : ℝ) = j + 2 := by push_cast; ring
  rw [e1, e2]
  calc ∫⁻ v in Set.Ioc (j : ℝ) (j + 2),
        ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2
      ≤ ∫⁻ v in Set.Ioc (j : ℝ) (j + 2), ENNReal.ofReal (K₂ ^ 2) * ‖x v.toNNReal ω‖ₑ ^ 2 :=
        lintegral_mono fun v => as_g_le h21 _ _
    _ = ENNReal.ofReal (K₂ ^ 2) * ∫⁻ v in Set.Ioc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr; exact Set.Ioc_subset_Icc_self
theorem as_drift_incr {ω : Ω} (hω : ω ∈ goodSet S f u τ x) {t s : ℝ≥0} (hts : t ≤ s) :
    ‖x s ω - x t ω - (martC S f u τ x₀ x s ω - martC S f u τ x₀ x t ω)‖ₑ ≤
      ∫⁻ v in Set.Ioc (t : ℝ) s, ‖drift S f u τ x v.toNNReal ω‖ₑ := by
  have hI : ∀ a : ℝ≥0, (∫ v in Set.Icc (0 : ℝ) a, drift S f u τ x v.toNNReal ω)
      = ∫ v in (0 : ℝ)..a, drift S f u τ x v.toNNReal ω := fun a => by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (NNReal.coe_nonneg a)]
  have hii : ∀ a : ℝ≥0, IntervalIntegrable (fun v : ℝ => drift S f u τ x v.toNNReal ω)
      volume 0 a := fun a =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg a)).2 (hω.2 a)
  have e : x s ω - x t ω - (martC S f u τ x₀ x s ω - martC S f u τ x₀ x t ω)
      = (∫ v in (0 : ℝ)..s, drift S f u τ x v.toNNReal ω)
        - ∫ v in (0 : ℝ)..t, drift S f u τ x v.toNNReal ω := by
    rw [x_eq_martC (x₀ := x₀) hω s, x_eq_martC (x₀ := x₀) hω t, hI, hI]; abel
  rw [e, intervalIntegral.integral_interval_sub_left (hii s) (hii t),
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hts)]
  exact enorm_integral_le_lintegral_enorm _
theorem as_drift_int (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃) {ω : Ω}
    (hω : ω ∈ goodSet S f u τ x) (j : ℕ) :
    ∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖drift S f u τ x v.toNNReal ω‖ₑ ≤
      ENNReal.ofReal K₁ * ((∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2)
          ^ (1 / 2 : ℝ) * ENNReal.ofReal 2 ^ (1 / 2 : ℝ))
      + ENNReal.ofReal K₃ * ((∫⁻ v in Set.Icc (j : ℝ) (j + 2),
          ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal 2 ^ (1 / 2 : ℝ)) := by
  have hm1 : Measurable (fun v : ℝ => ‖x v.toNNReal ω‖ₑ) :=
    (hω.1.measurable.comp measurable_real_toNNReal).enorm
  have hm2 : Measurable (fun v : ℝ => ‖x (delta τ v.toNNReal) ω‖ₑ) :=
    (hω.1.measurable.comp ((as_delta_meas τ).comp measurable_real_toNNReal)).enorm
  have hvol : volume (Set.Icc (j : ℝ) (j + 2)) = ENNReal.ofReal 2 := by
    rw [Real.volume_Icc]; congr 1; ring
  calc _ ≤ ∫⁻ v in Set.Icc (j : ℝ) (j + 2), (ENNReal.ofReal K₁ * ‖x v.toNNReal ω‖ₑ
          + ENNReal.ofReal K₃ * ‖x (delta τ v.toNNReal) ω‖ₑ) := by
        refine lintegral_mono fun v => ?_
        simp only [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (drift_bound h21 h22 _ _)).trans ?_
        refine ENNReal.ofReal_add_le.trans ?_
        exact add_le_add (as_ofReal_mul_le _ _ (norm_nonneg _))
          (as_ofReal_mul_le _ _ (norm_nonneg _))
    _ = ENNReal.ofReal K₁ * (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ)
        + ENNReal.ofReal K₃ * ∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x (delta τ v.toNNReal) ω‖ₑ := by
        rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
          lintegral_const_mul _ hm2]
    _ ≤ _ := by
        rw [← hvol]
        exact add_le_add (by gcongr; exact as_holder hm1) (by gcongr; exact as_holder hm2)
theorem as_mart_osc (j : ℕ) (ω : Ω) {r : ℝ} (hr : r ∈ Set.Icc (j : ℝ) (j + 2)) :
    ‖martC S f u τ x₀ x r.toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ≤
      (⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
        ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2)
          ^ (1 / 2 : ℝ) := by
  apply as_sqrt_le
  exact as_le_iSup_rat
    (fun r : ℝ => ‖martC S f u τ x₀ x r.toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2)
    ((ENNReal.continuous_pow 2).comp
      ((((martC_cont (S := S) (f := f) (u := u) (τ := τ) (x₀ := x₀) (x := x) ω).comp
      continuous_real_toNNReal).sub continuous_const).enorm)) (by linarith) hr
theorem as_path (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃) {ω : Ω}
    (hω : ω ∈ goodSet S f u τ x) (t : ℝ≥0) (j : ℕ) (hj1 : (j : ℝ) ≤ t) (hj2 : (t : ℝ) < j + 1) :
    ‖x t ω‖ₑ ≤ (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2) ^ (1 / 2 : ℝ)
      + ((ENNReal.ofReal K₁ * ((∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2)
          ^ (1 / 2 : ℝ) * ENNReal.ofReal 2 ^ (1 / 2 : ℝ))
      + ENNReal.ofReal K₃ * ((∫⁻ v in Set.Icc (j : ℝ) (j + 2),
          ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal 2 ^ (1 / 2 : ℝ)))
      + 2 * (⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
        ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2)
          ^ (1 / 2 : ℝ)) := by
  generalize hD : (ENNReal.ofReal K₁ * ((∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2)
          ^ (1 / 2 : ℝ) * ENNReal.ofReal 2 ^ (1 / 2 : ℝ))
      + ENNReal.ofReal K₃ * ((∫⁻ v in Set.Icc (j : ℝ) (j + 2),
          ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal 2 ^ (1 / 2 : ℝ))) = D
  generalize hW : (⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
        ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2) = W
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have hpt : ∀ v ∈ Set.Ico (t : ℝ) (t + 1),
      ‖x t ω‖ₑ ≤ ‖x v.toNNReal ω‖ₑ + (D + 2 * W ^ (1 / 2 : ℝ)) := by
    intro v hv
    have hv0 : 0 ≤ v := ht0.trans hv.1
    have hts : t ≤ v.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hv0]; exact hv.1
    have hA := as_drift_incr (x₀ := x₀) hω hts
    have hsub : Set.Ioc (t : ℝ) (v.toNNReal : ℝ) ⊆ Set.Icc (j : ℝ) (j + 2) := by
      rw [Real.coe_toNNReal _ hv0]
      intro y hy
      constructor <;> linarith [hy.1, hy.2, hv.2]
    have hDb : ∫⁻ y in Set.Ioc (t : ℝ) (v.toNNReal : ℝ), ‖drift S f u τ x y.toNNReal ω‖ₑ ≤ D :=
      hD ▸ (lintegral_mono_set hsub).trans (as_drift_int h21 h22 hω j)
    have hM1 := as_mart_osc (S := S) (f := f) (u := u) (τ := τ) (x₀ := x₀) (x := x) j ω
      (r := v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hM2 := as_mart_osc (S := S) (f := f) (u := u) (τ := τ) (x₀ := x₀) (x := x) j ω
      (r := (t : ℝ)) ⟨hj1, by linarith⟩
    rw [Real.toNNReal_coe, hW] at hM2
    rw [hW] at hM1
    have e : x t ω = x v.toNNReal ω
        - (x v.toNNReal ω - x t ω - (martC S f u τ x₀ x v.toNNReal ω - martC S f u τ x₀ x t ω))
        - ((martC S f u τ x₀ x v.toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω)
          - (martC S f u τ x₀ x t ω - martC S f u τ x₀ x (j : ℝ≥0) ω)) := by abel
    calc ‖x t ω‖ₑ = ‖x v.toNNReal ω
        - (x v.toNNReal ω - x t ω - (martC S f u τ x₀ x v.toNNReal ω - martC S f u τ x₀ x t ω))
        - ((martC S f u τ x₀ x v.toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω)
          - (martC S f u τ x₀ x t ω - martC S f u τ x₀ x (j : ℝ≥0) ω))‖ₑ := congrArg _ e
      _ ≤ ‖x v.toNNReal ω‖ₑ
          + ‖x v.toNNReal ω - x t ω - (martC S f u τ x₀ x v.toNNReal ω
              - martC S f u τ x₀ x t ω)‖ₑ
          + (‖martC S f u τ x₀ x v.toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ
            + ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ) :=
          enorm_sub_le.trans (add_le_add enorm_sub_le enorm_sub_le)
      _ ≤ ‖x v.toNNReal ω‖ₑ + D + (W ^ (1 / 2 : ℝ) + W ^ (1 / 2 : ℝ)) := by
          gcongr
          exact hA.trans hDb
      _ = ‖x v.toNNReal ω‖ₑ + (D + 2 * W ^ (1 / 2 : ℝ)) := by ring
  have hm1 : Measurable (fun v : ℝ => ‖x v.toNNReal ω‖ₑ) :=
    (hω.1.measurable.comp measurable_real_toNNReal).enorm
  have hvol : volume (Set.Ico (t : ℝ) (t + 1)) = 1 := by
    rw [Real.volume_Ico]; simp
  have hsub2 : Set.Ico (t : ℝ) (t + 1) ⊆ Set.Icc (j : ℝ) (j + 2) := by
    intro y hy
    constructor <;> linarith [hy.1, hy.2]
  have hH := as_holder (s := Set.Ico (t : ℝ) (t + 1)) hm1
  rw [hvol, ENNReal.one_rpow, mul_one] at hH
  calc ‖x t ω‖ₑ = ∫⁻ v in Set.Ico (t : ℝ) (t + 1), ‖x t ω‖ₑ := by
        rw [setLIntegral_const, hvol, mul_one]
    _ ≤ ∫⁻ v in Set.Ico (t : ℝ) (t + 1), (‖x v.toNNReal ω‖ₑ + (D + 2 * W ^ (1 / 2 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ico hpt
    _ = (∫⁻ v in Set.Ico (t : ℝ) (t + 1), ‖x v.toNNReal ω‖ₑ) + (D + 2 * W ^ (1 / 2 : ℝ)) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol, mul_one]
    _ ≤ (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2) ^ (1 / 2 : ℝ)
          + (D + 2 * W ^ (1 / 2 : ℝ)) := by
        gcongr
        exact hH.trans (ENNReal.rpow_le_rpow (lintegral_mono_set hsub2) (by norm_num))
theorem as_final (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃) {ω : Ω}
    (hω : ω ∈ goodSet S f u τ x)
    (h1 : ∫⁻ v in Set.Ici (0 : ℝ), ‖x v.toNNReal ω‖ₑ ^ 2 ≠ ⊤)
    (h2 : ∫⁻ v in Set.Ici (0 : ℝ), ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2 ≠ ⊤)
    (h3 : Tendsto (fun j : ℕ => ⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
        ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2)
        atTop (𝓝 0)) :
    Tendsto (fun t : ℝ≥0 => x t ω) atTop (𝓝 0) := by
  have hx1 := as_sqrt_tendsto (as_Icc_tendsto _ h1)
  have hx2 := as_sqrt_tendsto (as_Icc_tendsto _ h2)
  have hc : ENNReal.ofReal 2 ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hm1 := ENNReal.Tendsto.mul_const hx1 (Or.inr hc)
  have hm2 := ENNReal.Tendsto.mul_const hx2 (Or.inr hc)
  rw [zero_mul] at hm1 hm2
  have hB := hx1.add (((as_cmul_tendsto hm1 (ENNReal.ofReal_ne_top (r := K₁))).add
    (as_cmul_tendsto hm2 (ENNReal.ofReal_ne_top (r := K₃)))).add
    (as_cmul_tendsto (as_sqrt_tendsto h3) (c := 2) (by norm_num)))
  simp only [add_zero] at hB
  rw [tendsto_iff_edist_tendsto_0]
  have hfl : Tendsto (fun t : ℝ≥0 => ⌊(t : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hB.comp hfl)
    (fun _ => bot_le) (fun t => ?_)
  simp only [edist_zero_right, Function.comp_apply]
  exact as_path (x₀ := x₀) h21 h22 hω t ⌊(t : ℝ)⌋₊ (Nat.floor_le (NNReal.coe_nonneg t))
    (Nat.lt_floor_add_one _)
end AS
theorem as_of_hinf {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {K₁ K₂ K₃ : ℝ} (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    {τ : ℝ≥0} (hτ : 0 < τ) (hτK : (τ : ℝ) ≤ 1 / (4 * K₃)) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSol S f u g τ x₀ x J)
    (hinf : ∫⁻ s in Set.Ici (0 : ℝ), ∫⁻ ω, ‖x s.toNNReal ω‖ₑ ^ 2 ∂P < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => x t ω) atTop (𝓝 0) := by
  have hxm := as_prog_meas hx.prog
  have hF : Measurable (fun q : Ω × ℝ => ‖x q.2.toNNReal q.1‖ₑ ^ 2) :=
    ((hxm.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)).enorm).pow_const 2
  have hGx : Measurable (fun q : Ω × ℝ => x (delta τ q.2.toNNReal) q.1) :=
    hxm.comp (((as_delta_meas τ).comp measurable_snd.real_toNNReal).prodMk measurable_fst)
  have hG : Measurable (fun q : Ω × ℝ => ‖x (delta τ q.2.toNNReal) q.1‖ₑ ^ 2) :=
    hGx.enorm.pow_const 2
  have hH : Measurable
      (fun q : Ω × ℝ => ‖x q.2.toNNReal q.1 - x (delta τ q.2.toNNReal) q.1‖ₑ ^ 2) :=
    (((hxm.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)).sub hGx).enorm).pow_const 2
  have hFi : ∀ s : Set ℝ, Measurable (fun ω => ∫⁻ v in s, ‖x v.toNNReal ω‖ₑ ^ 2) :=
    fun s => by
      have := hF.lintegral_prod_right' (ν := volume.restrict s)
      exact this
  have hGi : ∀ s : Set ℝ,
      Measurable (fun ω => ∫⁻ v in s, ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) :=
    fun s => by
      have := hG.lintegral_prod_right' (ν := volume.restrict s)
      exact this
  have hHi : ∀ s : Set ℝ, Measurable
      (fun ω => ∫⁻ v in s, ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2) :=
    fun s => by
      have := hH.lintegral_prod_right' (ν := volume.restrict s)
      exact this
  have hFv : ∀ ω, Measurable (fun v : ℝ => ‖x v.toNNReal ω‖ₑ ^ 2) :=
    fun ω => by
      have := hF.comp (measurable_prodMk_left (x := ω) (β := ℝ))
      exact this
  have hHv : ∀ ω, Measurable
      (fun v : ℝ => ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2) :=
    fun ω => by
      have := hH.comp (measurable_prodMk_left (x := ω) (β := ℝ))
      exact this
  have hEx : ∫⁻ ω, (∫⁻ v in Set.Ici (0 : ℝ), ‖x v.toNNReal ω‖ₑ ^ 2) ∂P < ⊤ := by
    have hFa : AEMeasurable (Function.uncurry fun (ω : Ω) (v : ℝ) => ‖x v.toNNReal ω‖ₑ ^ 2)
        (P.prod (volume.restrict (Set.Ici (0 : ℝ)))) := hF.aemeasurable
    have := lintegral_lintegral_swap hFa
    rw [this]
    exact hinf
  have hptw : ∀ (ω : Ω) (v : ℝ), ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2 ≤ 2 * ‖x v.toNNReal ω‖ₑ ^ 2
      + 2 * ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 := by
    intro ω v
    refine le_trans ?_ (as_sq_add _ _)
    gcongr
    calc ‖x (delta τ v.toNNReal) ω‖ₑ
        = ‖x v.toNNReal ω - (x v.toNNReal ω - x (delta τ v.toNNReal) ω)‖ₑ := by
          rw [sub_sub_cancel]
      _ ≤ _ := enorm_sub_le
  have hEd : ∫⁻ ω, (∫⁻ v in Set.Ici (0 : ℝ), ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) ∂P < ⊤ := by
    have hsamp := unstopped_sampling h21 h22 hx hτ hτK
    have hEH := hsamp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEx)
    calc _ ≤ ∫⁻ ω, (2 * (∫⁻ v in Set.Ici (0 : ℝ), ‖x v.toNNReal ω‖ₑ ^ 2)
          + 2 * ∫⁻ v in Set.Ici (0 : ℝ),
            ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          refine (lintegral_mono fun v => hptw ω v).trans (le_of_eq ?_)
          rw [lintegral_add_left ((hFv ω).const_mul 2), lintegral_const_mul _ (hFv ω),
            lintegral_const_mul _ (hHv ω)]
      _ = 2 * (∫⁻ ω, (∫⁻ v in Set.Ici (0 : ℝ), ‖x v.toNNReal ω‖ₑ ^ 2) ∂P)
          + 2 * ∫⁻ ω, (∫⁻ v in Set.Ici (0 : ℝ),
            ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2) ∂P := by
          rw [lintegral_add_left ((hFi _).const_mul 2), lintegral_const_mul _ (hFi _),
            lintegral_const_mul _ (hHi _)]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) hEx,
            ENNReal.mul_lt_top (by norm_num) hEH⟩
  have hae1 : ∀ᵐ ω ∂P, (∫⁻ v in Set.Ici (0 : ℝ), ‖x v.toNNReal ω‖ₑ ^ 2) < ⊤ :=
    ae_lt_top (hFi _) hEx.ne
  have hae2 : ∀ᵐ ω ∂P, (∫⁻ v in Set.Ici (0 : ℝ), ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) < ⊤ :=
    ae_lt_top (hGi _) hEd.ne
  have hWsum : ∫⁻ ω, (∑' j : ℕ, ⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
        ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2) ∂P
      < ⊤ := by
    rw [lintegral_tsum (fun j => (as_W_meas hx j).aemeasurable)]
    calc _ ≤ ∑' j : ℕ, 4 * (ENNReal.ofReal (K₂ ^ 2) *
          ∫⁻ ω, (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2) ∂P) :=
          ENNReal.tsum_le_tsum fun j => as_W_int hx h21 j
      _ = 4 * (ENNReal.ofReal (K₂ ^ 2) *
          ∫⁻ ω, (∑' j : ℕ, ∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2) ∂P) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            lintegral_tsum (fun j => (hFi _).aemeasurable)]
      _ ≤ 4 * (ENNReal.ofReal (K₂ ^ 2) *
          ∫⁻ ω, (2 * ∫⁻ v in Set.Ici (0 : ℝ), ‖x v.toNNReal ω‖ₑ ^ 2) ∂P) := by
          gcongr with ω
          exact as_tsum_Icc _
      _ < ⊤ := by
          rw [lintegral_const_mul _ (hFi _)]
          exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top (by norm_num) hEx))
  have hae3 : ∀ᵐ ω ∂P, (∑' j : ℕ, ⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
        ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2) < ⊤ :=
    ae_lt_top (Measurable.ennreal_tsum fun j => as_W_meas hx j) hWsum.ne
  filter_upwards [goodSet_ae hx, hae1, hae2, hae3] with ω hω h1 h2 h3
  exact as_final h21 h22 hω h1.ne h2.ne (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h3.ne)
end You2015.Asymp.Lib


