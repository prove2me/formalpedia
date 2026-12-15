-- Prove2me | solution 1 for ApproxVI.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:23:33.310283+00:00
-- url     : https://prove2.me/submissions/9e0fae87-ea75-4d73-ac40-b497f46184bf

import Mathlib
import Definitions.hex_02.hex_ad.Def_ApproxVI_euclNorm
import Definitions.hex_26.hex_9e.Def_ApproxVI_tSeq

open MeasureTheory Filter Topology

lemma real_conv {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) (a : ℕ → ℝ)
    (ha_sq : Summable fun n => a n ^ 2)
    (Y : ℕ → Ω → ℝ)
    (hY_adapt : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y (n + 1)))
    (hY_sq : ∀ n, MemLp (Y (n + 1)) 2 μ)
    (hY_mds : ∀ n, μ[Y (n + 1) | ℱ n] =ᵐ[μ] 0)
    (B : ℝ) (hB : ∀ n, ∫ ω, (Y (n + 1) ω) ^ 2 ∂μ ≤ B) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun n => ∑ i ∈ Finset.range n, a i * Y (i + 1) ω) atTop (𝓝 L) := by
  set N : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, a i * Y (i + 1) ω with hN
  have hNsm : ∀ n, StronglyMeasurable[ℱ n] (N n) := by
    intro n
    show StronglyMeasurable[ℱ n] (fun ω => ∑ i ∈ Finset.range n, a i * Y (i + 1) ω)
    refine Finset.stronglyMeasurable_fun_sum _ (fun i hi => ?_)
    have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
    exact ((hY_adapt i).mono (ℱ.mono hi')).const_mul (a i)
  have hYint : ∀ i, Integrable (Y (i + 1)) μ := fun i => (hY_sq i).integrable (by norm_num)
  have hNmem : ∀ n, MemLp (N n) 2 μ := by
    intro n
    have : N n = ∑ i ∈ Finset.range n, (fun ω => a i * Y (i + 1) ω) := by
      ext ω; simp [hN]
    rw [this]
    exact memLp_finsetSum' _ (fun i _ => (hY_sq i).const_mul (a i))
  have hNint : ∀ n, Integrable (N n) μ := fun n => (hNmem n).integrable (by norm_num)
  have hstep : ∀ n, N (n + 1) = N n + fun ω => a n * Y (n + 1) ω := by
    intro n; ext ω; simp [hN, Finset.sum_range_succ]
  have hmart : Martingale N ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat (fun n => hNsm n) hNint (fun n => ?_)
    have : N (n + 1) - N n = a n • Y (n + 1) := by
      rw [hstep n]; ext ω; simp
    rw [this]
    filter_upwards [condExp_smul (a n) (Y (n + 1)) (ℱ n), hY_mds n] with ω h1 h2
    rw [h1]; simp [h2]
  -- L2 bound
  have hcross : ∀ n, ∫ ω, N n ω * Y (n + 1) ω ∂μ = 0 := by
    intro n
    have hint : Integrable (N n * Y (n + 1)) μ := (hNmem n).integrable_mul (hY_sq n)
    have h1 := condExp_mul_of_stronglyMeasurable_left (hNsm n) hint (hYint n)
    have h2 : μ[N n * Y (n + 1) | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [h1, hY_mds n] with ω a1 a2
      rw [a1]; simp [a2]
    have := integral_condExp (μ := μ) (m := ℱ n) (ℱ.le n) (f := N n * Y (n + 1))
    simp only [Pi.mul_apply] at this
    rw [← this, integral_congr_ae h2]; simp
  have hL2 : ∀ n, ∫ ω, (N n ω) ^ 2 ∂μ ≤ B * ∑ i ∈ Finset.range n, a i ^ 2 := by
    intro n
    induction n with
    | zero => simp [hN]
    | succ n ih =>
      have e : ∀ ω, N (n + 1) ω ^ 2 = N n ω ^ 2 + 2 * a n * (N n ω * Y (n + 1) ω)
          + a n ^ 2 * Y (n + 1) ω ^ 2 := by
        intro ω; rw [hstep n]; simp; ring
      have i1 : Integrable (fun ω => N n ω ^ 2) μ := (hNmem n).integrable_sq
      have i2 : Integrable (fun ω => N n ω * Y (n + 1) ω) μ := (hNmem n).integrable_mul (hY_sq n)
      have i3 : Integrable (fun ω => Y (n + 1) ω ^ 2) μ := (hY_sq n).integrable_sq
      simp_rw [e]
      have i4 : Integrable (fun ω => N n ω ^ 2 + 2 * a n * (N n ω * Y (n + 1) ω)) μ :=
        i1.add (i2.const_mul _)
      have i5 : Integrable (fun ω => a n ^ 2 * Y (n + 1) ω ^ 2) μ := i3.const_mul _
      rw [integral_add i4 i5, integral_add i1 (i2.const_mul _),
        integral_const_mul, integral_const_mul, hcross, Finset.sum_range_succ]
      have := hB n
      have h4 : a n ^ 2 * ∫ ω, Y (n + 1) ω ^ 2 ∂μ ≤ a n ^ 2 * B :=
        mul_le_mul_of_nonneg_left this (sq_nonneg _)
      nlinarith
  have hB0 : 0 ≤ B := le_trans (integral_nonneg (fun ω => sq_nonneg _)) (hB 0)
  set S := ∑' n, a n ^ 2 with hS
  have hpart : ∀ n, ∑ i ∈ Finset.range n, a i ^ 2 ≤ S :=
    fun n => ha_sq.sum_le_tsum _ (fun i _ => sq_nonneg _)
  have hL1 : ∀ n, eLpNorm (N n) 1 μ ≤ ((1 + B * S).toNNReal : ENNReal) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hNint n)]
    show _ ≤ ENNReal.ofReal _
    apply ENNReal.ofReal_le_ofReal
    have : ∫ ω, ‖N n ω‖ ∂μ ≤ ∫ ω, (1 + N n ω ^ 2) ∂μ := by
      apply integral_mono (hNint n).norm (integrable_const _ |>.add (hNmem n).integrable_sq)
      intro ω
      simp only [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_abs (N n ω), abs_nonneg (N n ω)]
    rw [integral_add (integrable_const _) (hNmem n).integrable_sq] at this
    simp at this
    simp only [Real.norm_eq_abs]
    have h5 := hL2 n
    have h6 : B * ∑ i ∈ Finset.range n, a i ^ 2 ≤ B * S := mul_le_mul_of_nonneg_left (hpart n) hB0
    linarith
  filter_upwards [hmart.submartingale.ae_tendsto_limitProcess hL1] with ω hω
  exact ⟨_, hω⟩

open ApproxVI

theorem solution {d : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    (a : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop)
    (ha_sq : Summable fun n => a n ^ 2)
    (M x : ℕ → Ω → Fin d → ℝ)
    (hM_adapt : ∀ n, StronglyMeasurable[ℱ (n + 1)] (M (n + 1)))
    (hM_sq : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_mds : ∀ n, μ[M (n + 1) | ℱ n] =ᵐ[μ] 0)
    (K : ℝ) (hK : 0 < K)
    (hM_var : ∀ n, μ[fun ω => euclNorm (M (n + 1) ω) ^ 2 | ℱ n]
      ≤ᵐ[μ] fun ω => K * (1 + euclNorm (x n ω) ^ 2))
    (C₁ : ℝ) (hx_bdd : ∀ᵐ ω ∂μ, ∀ n, euclNorm (x n ω) ≤ C₁)
    (m l : ℕ → Ω → ℕ)
    (hml : ∀ ω n, tSeq a (m n ω) < tSeq a (l n ω))
    (hlm : ∀ ω n, tSeq a (l n ω) < tSeq a (m (n + 1) ω))
    (hlim : ∀ ω, Tendsto (fun n => tSeq a (l n ω) - tSeq a (m n ω)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      euclNorm (∑ i ∈ Finset.Ico (m n ω) (l n ω), a i • M (i + 1) ω) ≤ c := by
  have hmono : Monotone (tSeq a) := by
    apply monotone_nat_of_le_succ
    intro n; simp [tSeq, Finset.sum_range_succ, ha_nonneg n]
  have hlt : ∀ {p q : ℕ}, tSeq a p < tSeq a q → p < q := by
    intro p q h; by_contra hh; exact absurd (hmono (not_lt.1 hh)) (not_le.2 h)
  have hmn : ∀ ω n, n ≤ m n ω := by
    intro ω n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt ((hml ω n).trans (hlm ω n))))
  have hln : ∀ ω n, n ≤ l n ω := fun ω n => (hmn ω n).trans (hlt (hml ω n)).le
  have hmt : ∀ ω, Tendsto (fun n => m n ω) atTop atTop :=
    fun ω => tendsto_atTop_mono (hmn ω) tendsto_id
  have hlt' : ∀ ω, Tendsto (fun n => l n ω) atTop atTop :=
    fun ω => tendsto_atTop_mono (hln ω) tendsto_id
  have hint : ∀ n, Integrable (M (n + 1)) μ := fun n => (hM_sq n).integrable (by norm_num)
  have hB : ∀ n j, ∫ ω, (M (n + 1) ω j) ^ 2 ∂μ ≤ K * (1 + C₁ ^ 2) := by
    intro n j
    have hjint : ∀ i, Integrable (fun ω => (M (n + 1) ω i) ^ 2) μ :=
      fun i => ((hM_sq n).eval i).integrable_sq
    have hsqint : Integrable (fun ω => euclNorm (M (n + 1) ω) ^ 2) μ := by
      have : (fun ω => euclNorm (M (n + 1) ω) ^ 2) = fun ω => ∑ i, (M (n + 1) ω i) ^ 2 := by
        ext ω; unfold euclNorm; rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
      rw [this]; exact integrable_finsetSum _ (fun i _ => hjint i)
    have h1 : ∫ ω, (M (n + 1) ω j) ^ 2 ∂μ ≤ ∫ ω, euclNorm (M (n + 1) ω) ^ 2 ∂μ := by
      apply integral_mono (hjint j) hsqint
      intro ω
      show _ ≤ euclNorm (M (n + 1) ω) ^ 2
      unfold euclNorm
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
      exact Finset.single_le_sum (f := fun i => (M (n + 1) ω i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∫ ω, euclNorm (M (n + 1) ω) ^ 2 ∂μ
        = ∫ ω, (μ[fun ω => euclNorm (M (n + 1) ω) ^ 2 | ℱ n]) ω ∂μ :=
      (integral_condExp (ℱ.le n)).symm
    have h3 : ∫ ω, (μ[fun ω => euclNorm (M (n + 1) ω) ^ 2 | ℱ n]) ω ∂μ ≤ ∫ _ω, K * (1 + C₁ ^ 2) ∂μ := by
      apply integral_mono_ae integrable_condExp (integrable_const _)
      filter_upwards [hM_var n, hx_bdd] with ω h4 h5
      refine h4.trans ?_
      have := h5 n
      have h0 : 0 ≤ euclNorm (x n ω) := Real.sqrt_nonneg _
      have : euclNorm (x n ω) ^ 2 ≤ C₁ ^ 2 := by nlinarith
      nlinarith
    simp at h3
    linarith
  have hcomp : ∀ j : Fin d, ∀ᵐ ω ∂μ, ∃ L, Tendsto
      (fun n => ∑ i ∈ Finset.range n, a i * M (i + 1) ω j) atTop (𝓝 L) := by
    intro j
    refine real_conv μ ℱ a ha_sq (fun n ω => M n ω j) (fun n => ?_) (fun n => (hM_sq n).eval j)
      (fun n => ?_) (K * (1 + C₁ ^ 2)) (fun n => hB n j)
    · exact (continuous_apply j).comp_stronglyMeasurable (hM_adapt n)
    · have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp_condExp_comm
        (hint n) (m := ℱ n)
      filter_upwards [h, hM_mds n] with ω h1 h2
      simp only [Function.comp_apply, ContinuousLinearMap.proj_apply] at h1
      have h3 : (μ[fun ω => M (n + 1) ω j | ℱ n]) ω = (μ[M (n + 1) | ℱ n]) ω j := by
        rw [h1]; rfl
      rw [h3, h2]; rfl
  have hall : ∀ᵐ ω ∂μ, ∀ j : Fin d, ∃ L, Tendsto
      (fun n => ∑ i ∈ Finset.range n, a i * M (i + 1) ω j) atTop (𝓝 L) :=
    ae_all_iff.2 hcomp
  filter_upwards [hall] with ω hω
  choose L hL using hω
  set S : ℕ → Fin d → ℝ := fun n => ∑ i ∈ Finset.range n, a i • M (i + 1) ω with hS
  have hSt : Tendsto S atTop (𝓝 L) := by
    rw [tendsto_pi_nhds]
    intro j
    have := hL j
    refine this.congr (fun n => ?_)
    simp [hS, Finset.sum_apply]
  have hdiff : Tendsto (fun n => S (l n ω) - S (m n ω)) atTop (𝓝 0) := by
    have h1 := hSt.comp (hlt' ω)
    have h2 := hSt.comp (hmt ω)
    simpa using h1.sub h2
  have hcont : Continuous (fun z : Fin d → ℝ => euclNorm z) := by
    unfold euclNorm; fun_prop
  have h0 : euclNorm (0 : Fin d → ℝ) = 0 := by simp [euclNorm]
  have := (hcont.tendsto 0).comp hdiff
  rw [h0] at this
  filter_upwards [this.eventually (gt_mem_nhds hc)] with n hn
  have e : ∑ i ∈ Finset.Ico (m n ω) (l n ω), a i • M (i + 1) ω = S (l n ω) - S (m n ω) := by
    simp only [hS]
    rw [← Finset.sum_range_add_sum_Ico _ (hlt (hml ω n)).le]
    abel
  rw [e]
  exact hn.le
