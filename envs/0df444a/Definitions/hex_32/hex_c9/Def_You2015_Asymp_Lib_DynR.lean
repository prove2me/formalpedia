-- Prove2me | Definitions.hex_32.hex_c9.Def_You2015_Asymp_Lib_DynR
-- name    : You2015_Asymp_Lib_DynR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:33.672752+00:00
-- url     : https://prove2.me/theorems/32c9152b-3139-445a-9f92-7042503ab7c0
-- title:
--   Support library for You et al. (2015): Dynkin telescoping — Taylor errors
-- statement:
--   The expected second-order Taylor-remainder part of the telescoping sum tends to $0$ as $L\to\infty$. The remainder is pathwise bounded by $O(2^{-L})$ plus the oscillation of $U_{xx}$ times the quadratic variation sum $Q_L=\sum_k|\Delta M_k|^2$, and $\mathbb E Q_L^2$ is bounded uniformly in $L$, which gives uniform integrability.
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
theorem dynR_grid_succ (T : ℝ≥0) (L k : ℕ) : grid T L (k + 1) = grid T L k + T / 2 ^ L := by
  unfold grid; push_cast; ring
theorem dynR_grid_mono (T : ℝ≥0) (L : ℕ) {k k' : ℕ} (h : k ≤ k') : grid T L k ≤ grid T L k' := by
  unfold grid; gcongr
theorem dynR_grid_le (T : ℝ≥0) (L : ℕ) {k : ℕ} (h : k ≤ 2 ^ L) : grid T L k ≤ T := by
  unfold grid
  rw [div_le_iff₀ (by positivity)]
  calc (k : ℝ≥0) * T ≤ (2 ^ L : ℕ) * T := by gcongr
    _ = T * 2 ^ L := by push_cast; ring
theorem dynR_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {V'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hV : ∀ y, HasFDerivAt V (V' y) y) (hV' : ∀ y, HasFDerivAt V' (V'' y) y)
    (X X' M M' : E) {C ε η : ℝ} (hC : ‖V'' X‖ ≤ C)
    (hε : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖V'' (X + θ • (X' - X)) - V'' X‖ ≤ ε) (hη : 0 < η) :
    |(1 / 2) * (V'' X (X' - X) (X' - X) - V'' X (M' - M) (M' - M))
        + (V X' - V X - V' X (X' - X) - (1 / 2) * V'' X (X' - X) (X' - X))|
      ≤ (C * (1 + 1 / η) + 2 * ε) * ‖(X' - X) - (M' - M)‖ ^ 2
        + (C * η + 2 * ε) * ‖M' - M‖ ^ 2 := by
  have hε0 : 0 ≤ ε := by
    have := hε 0 ⟨le_rfl, zero_le_one⟩
    exact le_trans (by positivity) this
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  set a := (X' - X) - (M' - M) with ha
  set mm := M' - M with hm
  have hX : X' - X = a + mm := by rw [ha, hm]; abel
  have hT := dyn_taylor hV hV' X (X' - X) hε
  rw [show X + (X' - X) = X' by abel] at hT
  have hbil : ∀ v w : E, |V'' X v w| ≤ C * ‖v‖ * ‖w‖ := by
    intro v w
    rw [← Real.norm_eq_abs]
    calc ‖V'' X v w‖ ≤ ‖V'' X v‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖V'' X‖ * ‖v‖ * ‖w‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖v‖ * ‖w‖ := by gcongr
  have hcross : V'' X (X' - X) (X' - X) - V'' X mm mm = V'' X a a + V'' X a mm + V'' X mm a := by
    rw [hX]; simp only [map_add, ContinuousLinearMap.add_apply]; ring
  have h1 := hbil a a
  have h2 := hbil a mm
  have h3 := hbil mm a
  set A := ‖a‖
  set Mn := ‖mm‖
  have hA : 0 ≤ A := norm_nonneg _
  have hMn : 0 ≤ Mn := norm_nonneg _
  have hnX : ‖X' - X‖ ≤ A + Mn := by rw [hX]; exact norm_add_le _ _
  have hnX2 : ‖X' - X‖ ^ 2 ≤ 2 * A ^ 2 + 2 * Mn ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hnX 2
    nlinarith [sq_nonneg (A - Mn)]
  have hamgm : 2 * A * Mn ≤ A ^ 2 / η + η * Mn ^ 2 := by
    have h0 : 0 ≤ (A - η * Mn) ^ 2 / η := by positivity
    have h' : (A - η * Mn) ^ 2 / η = A ^ 2 / η + η * Mn ^ 2 - 2 * A * Mn := by
      field_simp; ring
    linarith
  have hcr : |V'' X (X' - X) (X' - X) - V'' X mm mm| ≤ C * A ^ 2 + C * (2 * A * Mn) := by
    rw [hcross]
    calc |V'' X a a + V'' X a mm + V'' X mm a|
        ≤ |V'' X a a| + |V'' X a mm| + |V'' X mm a| := abs_add_three _ _ _
      _ ≤ C * A * A + C * A * Mn + C * Mn * A := by linarith
      _ = C * A ^ 2 + C * (2 * A * Mn) := by ring
  have hrem : |V X' - V X - V' X (X' - X) - (1 / 2) * V'' X (X' - X) (X' - X)|
      ≤ ε * (2 * A ^ 2 + 2 * Mn ^ 2) := hT.trans (by gcongr)
  have hCam : C * (2 * A * Mn) ≤ C * (A ^ 2 / η) + C * η * Mn ^ 2 := by
    have := mul_le_mul_of_nonneg_left hamgm hC0; nlinarith
  have hAη : 0 ≤ C * (A ^ 2 / η) := by positivity
  have hexp : (C * (1 + 1 / η) + 2 * ε) * A ^ 2 = C * A ^ 2 + C * (A ^ 2 / η) + 2 * ε * A ^ 2 := by
    ring
  rw [hexp]
  calc _ ≤ |(1 / 2) * (V'' X (X' - X) (X' - X) - V'' X mm mm)|
        + |V X' - V X - V' X (X' - X) - (1 / 2) * V'' X (X' - X) (X' - X)| := abs_add_le _ _
    _ ≤ (1 / 2) * (C * A ^ 2 + C * (2 * A * Mn)) + ε * (2 * A ^ 2 + 2 * Mn ^ 2) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hC0 (sq_nonneg A), mul_nonneg (mul_nonneg hC0 hη.le) (sq_nonneg Mn)]
theorem dynR_uc {n N : ℕ} {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hc : ∀ i, Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ≥0 => Uxx p.1 i p.2)) (R T : ℝ≥0) :
    ∀ ε > 0, ∃ δ > 0, ∀ (i : Fin N) (y y' : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0),
      ‖y‖ ≤ R → ‖y'‖ ≤ R → t ≤ T → ‖y - y'‖ < δ → ‖Uxx y i t - Uxx y' i t‖ < ε := by
  intro ε hε
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.Icc (0 : ℝ≥0) T) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hev : ∀ i : Fin N, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (y y' : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0),
      ‖y‖ ≤ R → ‖y'‖ ≤ R → t ≤ T → ‖y - y'‖ < δ → ‖Uxx y i t - Uxx y' i t‖ < ε := by
    intro i
    have hu := hK.uniformContinuousOn_of_continuous (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ≥0 => Uxx p.1 i p.2)
      (by exact (hc i).continuousOn)
    obtain ⟨δ, hδ, hδ'⟩ := (Metric.uniformContinuousOn_iff (β := EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).1 (by exact hu) ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'' y y' t hy hy' ht hyy
    have hm1 : (y, t) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.Icc (0 : ℝ≥0) T :=
      ⟨by simpa using hy, bot_le, ht⟩
    have hm2 : (y', t) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.Icc (0 : ℝ≥0) T :=
      ⟨by simpa using hy', bot_le, ht⟩
    have hd : dist (y, t) (y', t) < δ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      simpa using hyy.trans hδ''.2
    have := hδ' _ hm1 _ hm2 hd
    first
      | simpa [dist_eq_norm] using this
      | exact lt_of_eq_of_lt (dist_eq_norm _ _).symm this
      | exact (by exact (dist_eq_norm (Uxx y i t) (Uxx y' i t)).symm.trans_lt this)
  obtain ⟨δ, hδ1, hδ2⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ2, hδ1⟩
theorem dynR_ui {P : Measure Ω} [IsProbabilityMeasure P] {F Y : ℕ → Ω → ℝ}
    (hF : ∀ L, Integrable (F L) P) (hYi : ∀ L, Integrable (Y L) P)
    (hY2i : ∀ L, Integrable (fun ω => Y L ω ^ 2) P) {K : ℝ}
    (hK : ∀ L, ∫ ω, Y L ω ^ 2 ∂P ≤ K) (hY0 : ∀ L, ∀ᵐ ω ∂P, 0 ≤ Y L ω) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ L, ∀ᵐ ω ∂P, |F L ω| ≤ C * (1 + Y L ω))
    (hev : ∀ η > 0, ∀ᵐ ω ∂P, ∀ᶠ L in atTop, |F L ω| ≤ η * (1 + Y L ω)) :
    Tendsto (fun L => ∫ ω, F L ω ∂P) atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := (integral_nonneg fun ω => sq_nonneg (Y 0 ω)).trans (hK 0)
  have hEY : ∀ L, ∫ ω, Y L ω ∂P ≤ (1 + K) / 2 := by
    intro L
    have h1 : ∫ ω, Y L ω ∂P ≤ ∫ ω, (1 + Y L ω ^ 2) / 2 ∂P :=
      integral_mono (hYi L) (((integrable_const 1).add (hY2i L)).div_const 2)
        fun ω => by nlinarith [sq_nonneg (Y L ω - 1)]
    rw [integral_div, integral_add (integrable_const 1) (hY2i L)] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    linarith [hK L]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set A := 1 + (1 + K) / 2 with hA
  have hApos : 0 < A := by rw [hA]; positivity
  set η := ε / (3 * A) with hη
  have hηpos : 0 < η := by positivity
  set lam := 3 * C * (2 + 2 * K) / ε + 1 with hlam
  have hlampos : 0 < lam := by positivity
  set h : ℕ → Ω → ℝ := fun L ω => min (max (|F L ω| - η * (1 + Y L ω)) 0) (C * lam) with hh
  have hhm : ∀ L, AEStronglyMeasurable (h L) P := by
    intro L
    have h1 := (hF L).1.aemeasurable
    have h2 := (hYi L).1.aemeasurable
    have : AEMeasurable (h L) P := by
      simp only [hh]
      exact (((continuous_abs.measurable.comp_aemeasurable h1).sub
        (aemeasurable_const.mul (aemeasurable_const.add h2))).max aemeasurable_const).min
        aemeasurable_const
    exact this.aestronglyMeasurable
  have hhb : ∀ L ω, 0 ≤ h L ω ∧ h L ω ≤ C * lam := fun L ω =>
    ⟨le_min (le_max_right _ _) (by positivity), min_le_right _ _⟩
  have hhi : ∀ L, Integrable (h L) P := fun L =>
    Integrable.of_bound (hhm L) (C * lam) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hhb L ω).1]; exact (hhb L ω).2)
  have hlim : Tendsto (fun L => ∫ ω, h L ω ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (F := h) (f := fun _ => (0 : ℝ))
      (fun _ => C * lam) hhm (integrable_const _)
      (fun L => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hhb L ω).1]; exact (hhb L ω).2)
      (by
        filter_upwards [hev η hηpos] with ω hω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hω] with L hL
        simp only [hh]
        rw [max_eq_right (by linarith), min_eq_left (by positivity)])
    simpa using this
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.1 hlim) (ε / 3) (by positivity)
  refine ⟨L₀, fun L hL => ?_⟩
  have hhL := hL₀ L hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => (hhb L ω).1)] at hhL
  rw [Real.dist_eq, sub_zero]
  have hpt : ∀ᵐ ω ∂P, |F L ω| ≤ η * (1 + Y L ω) + h L ω + C / lam * (1 + Y L ω) ^ 2 := by
    filter_upwards [hC L, hY0 L] with ω hCω hYω
    have hb := hhb L ω
    have hq : 0 ≤ C / lam * (1 + Y L ω) ^ 2 := by positivity
    by_cases hd : |F L ω| - η * (1 + Y L ω) ≤ 0
    · linarith
    · push Not at hd
      by_cases hd2 : |F L ω| - η * (1 + Y L ω) ≤ C * lam
      · have : h L ω = |F L ω| - η * (1 + Y L ω) := by
          simp only [hh]; rw [max_eq_left hd.le, min_eq_left hd2]
        linarith
      · push Not at hd2
        have hY1 : lam < 1 + Y L ω := by
          by_contra hcon
          push Not at hcon
          have : C * (1 + Y L ω) ≤ C * lam := mul_le_mul_of_nonneg_left hcon hC0.le
          nlinarith [abs_nonneg (F L ω), mul_pos hηpos (show (0:ℝ) < 1 + 0 by norm_num)]
        have : C * (1 + Y L ω) ≤ C / lam * (1 + Y L ω) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlampos]
          have : 0 ≤ C * (1 + Y L ω) := by positivity
          nlinarith
        nlinarith [mul_nonneg hηpos.le (show 0 ≤ 1 + Y L ω by linarith)]
  have hYsq : Integrable (fun ω => (1 + Y L ω) ^ 2) P := by
    have : (fun ω => (1 + Y L ω) ^ 2) = fun ω => 1 + 2 * Y L ω + Y L ω ^ 2 := by
      funext ω; ring
    rw [this]
    exact ((integrable_const 1).add ((hYi L).const_mul 2)).add (hY2i L)
  have hR1 : Integrable (fun ω => η * (1 + Y L ω)) P :=
    ((integrable_const 1).add (hYi L)).const_mul η
  have hR3 : Integrable (fun ω => C / lam * (1 + Y L ω) ^ 2) P := hYsq.const_mul _
  have hR12 : Integrable (fun ω => η * (1 + Y L ω) + h L ω) P := hR1.add (hhi L)
  have hint : ∫ ω, |F L ω| ∂P ≤ ∫ ω, (η * (1 + Y L ω) + h L ω + C / lam * (1 + Y L ω) ^ 2) ∂P :=
    integral_mono_ae (hF L).abs (hR12.add hR3) hpt
  have hY1 : Integrable (fun ω => 1 + Y L ω) P := (integrable_const 1).add (hYi L)
  rw [integral_add hR12 hR3, integral_add hR1 (hhi L), integral_const_mul,
    integral_const_mul, integral_add (integrable_const 1) (hYi L)] at hint
  have hsq : ∫ ω, (1 + Y L ω) ^ 2 ∂P ≤ 2 + 2 * K := by
    have : (fun ω => (1 + Y L ω) ^ 2) = fun ω => 1 + 2 * Y L ω + Y L ω ^ 2 := by
      funext ω; ring
    have i1 : Integrable (fun ω => 1 + 2 * Y L ω) P := (integrable_const 1).add ((hYi L).const_mul 2)
    rw [this, integral_add i1 (hY2i L),
      integral_add (integrable_const 1) ((hYi L).const_mul 2), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [hEY L, hK L]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  have e1 : η * (1 + ∫ ω, Y L ω ∂P) ≤ ε / 3 := by
    calc η * (1 + ∫ ω, Y L ω ∂P) ≤ η * A := by gcongr; linarith [hEY L]
      _ = ε / 3 := by rw [hη]; field_simp
  have e3 : C / lam * ∫ ω, (1 + Y L ω) ^ 2 ∂P < ε / 3 := by
    calc C / lam * ∫ ω, (1 + Y L ω) ^ 2 ∂P ≤ C / lam * (2 + 2 * K) := by gcongr
      _ < ε / 3 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hlampos, hlam]
        have : 0 < C * (2 + 2 * K) := by positivity
        field_simp
        nlinarith
  calc |∫ ω, F L ω ∂P| ≤ ∫ ω, |F L ω| ∂P := abs_integral_le_integral_abs
    _ < ε := by linarith
noncomputable def dynR_D {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω}
    (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (σ : Ω → ℝ≥0) (T : ℝ≥0) (L k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω
noncomputable def dynR_Q {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω}
    (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (σ : Ω → ℝ≥0) (T : ℝ≥0) (L : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ L), ‖dynR_D S f u τ x₀ x σ T L k ω‖ ^ 2
noncomputable def dynR_N {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω}
    (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (σ : Ω → ℝ≥0) (T : ℝ≥0) (L : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ L),
    inner ℝ (dynM S f u τ x₀ x σ T L k ω) (dynR_D S f u τ x₀ x σ T L k ω)
theorem dynR_inner_eq {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v w = ∑ i, v i * w i := by
  simp [PiLp.inner_apply, mul_comm]
theorem dynR_Q_eq {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω}
    (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (σ : Ω → ℝ≥0) (T : ℝ≥0) (L : ℕ) (ω : Ω) :
    dynR_Q S f u τ x₀ x σ T L ω = ‖dynM S f u τ x₀ x σ T L (2 ^ L) ω‖ ^ 2
      - ‖dynM S f u τ x₀ x σ T L 0 ω‖ ^ 2 - 2 * dynR_N S f u τ x₀ x σ T L ω := by
  have hstep : ∀ k, ‖dynM S f u τ x₀ x σ T L (k + 1) ω‖ ^ 2 - ‖dynM S f u τ x₀ x σ T L k ω‖ ^ 2
      = 2 * inner ℝ (dynM S f u τ x₀ x σ T L k ω) (dynR_D S f u τ x₀ x σ T L k ω)
        + ‖dynR_D S f u τ x₀ x σ T L k ω‖ ^ 2 := by
    intro k
    have : dynM S f u τ x₀ x σ T L (k + 1) ω
        = dynM S f u τ x₀ x σ T L k ω + dynR_D S f u τ x₀ x σ T L k ω := by
      unfold dynR_D; abel
    rw [this, norm_add_sq_real]; ring
  have htel := Finset.sum_range_sub (fun k => ‖dynM S f u τ x₀ x σ T L k ω‖ ^ 2) (2 ^ L)
  simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum] at htel
  unfold dynR_Q dynR_N
  linarith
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
theorem dynR_int {F : Ω → ℝ} (hm : AEStronglyMeasurable F P) (hb : ∃ c, ∀ᵐ ω ∂P, |F ω| ≤ c) :
    Integrable F P := by
  obtain ⟨c, hc⟩ := hb
  exact Integrable.of_bound hm c (by filter_upwards [hc] with ω h; rwa [Real.norm_eq_abs])
theorem dynR_Mb (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂P, ∀ L k, ‖dynM S f u τ x₀ x σ T L k ω‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := dynB_martC_bound H
  exact ⟨B, hB0, by filter_upwards [hB] with ω hω L k using hω _ (min_le_right _ _)⟩
theorem dynR_smM (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) : StronglyMeasurable (dynM S f u τ x₀ x σ T L k) :=
  (dynB_sm_M H L k).mono (S.𝓕.le _)
theorem dynR_orth (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[S.𝓕 (grid T L k)] Y) (hb : ∃ c, ∀ᵐ ω ∂P, |Y ω| ≤ c) (i : Fin n) :
    ∫ ω, Y ω * (dynR_D S f u τ x₀ x σ T L k ω) i ∂P = 0 := by
  obtain ⟨c, hc⟩ := hb
  set Y' : Ω → ℝ := fun ω => max (-c) (min (Y ω) c) with hY'def
  have hY' : StronglyMeasurable[S.𝓕 (grid T L k)] Y' :=
    (continuous_const.max (continuous_id.min continuous_const)).comp_stronglyMeasurable hY
  have hY'b : ∃ C, ∀ ω, |Y' ω| ≤ C := ⟨|c|, fun ω => by
    rw [abs_le]
    refine ⟨le_max_of_le_left (neg_le_neg (le_abs_self c)), max_le ?_ ?_⟩
    · linarith [neg_abs_le c, le_abs_self c]
    · exact (min_le_right _ _).trans (le_abs_self c)⟩
  have h0 := martC_stopped_incr H.hx H.hσ (dynR_grid_mono T L (Nat.le_succ k)) hY' hY'b i
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hc] with ω hω
  have h1 : Y ω ≤ c := (le_abs_self _).trans hω
  have h2 : -c ≤ Y ω := by linarith [neg_abs_le (Y ω)]
  have : Y' ω = Y ω := by simp only [hY'def]; rw [min_eq_left h1, max_eq_right h2]
  simp only [this, dynR_D, dynM]
theorem dynR_moments (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L, Integrable (dynR_Q S f u τ x₀ x σ T L) P ∧
      Integrable (fun ω => dynR_Q S f u τ x₀ x σ T L ω ^ 2) P ∧
      ∫ ω, dynR_Q S f u τ x₀ x σ T L ω ^ 2 ∂P ≤ 10 * B ^ 4 := by
  obtain ⟨B, hB0, hB⟩ := dynR_Mb H
  refine ⟨B, hB0, fun L => ?_⟩
  set M := fun k => dynM S f u τ x₀ x σ T L k with hM
  set D := fun k => dynR_D S f u τ x₀ x σ T L k with hD
  set a : ℕ → Ω → ℝ := fun k ω => inner ℝ (M k ω) (D k ω) with ha
  have hMs : ∀ k, StronglyMeasurable (M k) := fun k => dynR_smM H L k
  have hDs : ∀ k, StronglyMeasurable (D k) := fun k => (hMs (k + 1)).sub (hMs k)
  have has : ∀ k, StronglyMeasurable (a k) := fun k => (hMs k).inner (hDs k)
  have hDb : ∀ᵐ ω ∂P, ∀ k, ‖D k ω‖ ≤ 2 * B := by
    filter_upwards [hB] with ω hω k
    calc ‖D k ω‖ ≤ ‖M (k + 1) ω‖ + ‖M k ω‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hω L (k + 1), hω L k]
  have hab : ∀ᵐ ω ∂P, ∀ k, |a k ω| ≤ B * ‖D k ω‖ := by
    filter_upwards [hB] with ω hω k
    calc |a k ω| ≤ ‖M k ω‖ * ‖D k ω‖ := abs_real_inner_le_norm _ _
      _ ≤ B * ‖D k ω‖ := by gcongr; exact hω L k
  have hab2 : ∀ᵐ ω ∂P, ∀ k, |a k ω| ≤ 2 * B ^ 2 := by
    filter_upwards [hab, hDb] with ω h1 h2 k
    calc |a k ω| ≤ B * ‖D k ω‖ := h1 k
      _ ≤ B * (2 * B) := by gcongr; exact h2 k
      _ = 2 * B ^ 2 := by ring
  have haa : ∀ j k, Integrable (fun ω => a j ω * a k ω) P := fun j k =>
    dynR_int ((has j).mul (has k)).aestronglyMeasurable ⟨2 * B ^ 2 * (2 * B ^ 2), by
      filter_upwards [hab2] with ω h
      rw [abs_mul]; exact mul_le_mul (h j) (h k) (abs_nonneg _) (by positivity)⟩
  have hcoord : ∀ k (i : Fin n), StronglyMeasurable[S.𝓕 (grid T L k)] (fun ω => M k ω i) :=
    fun k i => mart_coord_sm (dynB_sm_M H L k) i
  have hcb : ∀ k (i : Fin n), ∀ᵐ ω ∂P, |M k ω i| ≤ B := fun k i => by
    filter_upwards [hB] with ω hω
    exact (PiLp.norm_apply_le (M k ω) i).trans (hω L k)
  have hDi : ∀ k (i : Fin n), StronglyMeasurable (fun ω => D k ω i) := fun k i =>
    mart_coord_sm (hDs k) i
  have hDib : ∀ k (i : Fin n), ∀ᵐ ω ∂P, |D k ω i| ≤ 2 * B := fun k i => by
    filter_upwards [hDb] with ω hω
    exact (PiLp.norm_apply_le (D k ω) i).trans (hω k)
  have hEa : ∀ k, ∫ ω, a k ω ∂P = 0 := by
    intro k
    have he : (fun ω => a k ω) = fun ω => ∑ i, M k ω i * D k ω i := by
      funext ω; simp only [ha]; exact dynR_inner_eq _ _
    rw [he, integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      exact dynR_orth H L k (hcoord k i) ⟨B, hcb k i⟩ i
    · intro i _
      refine dynR_int (((hcoord k i).mono (S.𝓕.le _)).mul (hDi k i)).aestronglyMeasurable
        ⟨B * (2 * B), ?_⟩
      filter_upwards [hcb k i, hDib k i] with ω h1 h2
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hB0
  have hoff : ∀ j k, j < k → ∫ ω, a j ω * a k ω ∂P = 0 := by
    intro j k hjk
    have hY : StronglyMeasurable[S.𝓕 (grid T L k)] (a j) := by
      have h1 := (dynB_sm_M H L j).mono (S.𝓕.mono (dynR_grid_mono T L hjk.le))
      have h2 := (dynB_sm_M H L (j + 1)).mono (S.𝓕.mono (dynR_grid_mono T L hjk))
      exact h1.inner (h2.sub h1)
    have he : (fun ω => a j ω * a k ω) = fun ω => ∑ i, (a j ω * M k ω i) * D k ω i := by
      funext ω; simp only [ha]; rw [dynR_inner_eq (M k ω), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he, integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      refine dynR_orth H L k (hY.mul (hcoord k i)) ⟨2 * B ^ 2 * B, ?_⟩ i
      filter_upwards [hab2, hcb k i] with ω h1 h2
      rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (h1 j) h2 (abs_nonneg _) (by positivity)
    · intro i _
      refine dynR_int ((((has j).mul ((hcoord k i).mono (S.𝓕.le _))).mul
        (hDi k i)).aestronglyMeasurable) ⟨2 * B ^ 2 * B * (2 * B), ?_⟩
      filter_upwards [hab2, hcb k i, hDib k i] with ω h1 h2 h3
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (h1 j) h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _)
        (by positivity)
  have hNdef : ∀ ω, dynR_N S f u τ x₀ x σ T L ω = ∑ k ∈ Finset.range (2 ^ L), a k ω := fun ω => rfl
  have hQdef : ∀ ω, dynR_Q S f u τ x₀ x σ T L ω = ∑ k ∈ Finset.range (2 ^ L), ‖D k ω‖ ^ 2 :=
    fun ω => rfl
  have hDsq : ∀ k, Integrable (fun ω => ‖D k ω‖ ^ 2) P := fun k =>
    dynR_int ((hDs k).norm.pow 2).aestronglyMeasurable ⟨(2 * B) ^ 2, by
      filter_upwards [hDb] with ω h
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (h k) 2⟩
  have hQi : Integrable (dynR_Q S f u τ x₀ x σ T L) P := by
    have : dynR_Q S f u τ x₀ x σ T L = fun ω => ∑ k ∈ Finset.range (2 ^ L), ‖D k ω‖ ^ 2 :=
      funext hQdef
    rw [this]; exact integrable_finsetSum _ fun k _ => hDsq k
  have hNi : Integrable (dynR_N S f u τ x₀ x σ T L) P := by
    have : dynR_N S f u τ x₀ x σ T L = fun ω => ∑ k ∈ Finset.range (2 ^ L), a k ω :=
      funext hNdef
    rw [this]
    exact integrable_finsetSum _ fun k _ =>
      dynR_int (has k).aestronglyMeasurable ⟨2 * B ^ 2, by filter_upwards [hab2] with ω h using h k⟩
  have hN2 : ∀ ω, dynR_N S f u τ x₀ x σ T L ω ^ 2
      = ∑ j ∈ Finset.range (2 ^ L), ∑ k ∈ Finset.range (2 ^ L), a j ω * a k ω := by
    intro ω; rw [hNdef, sq, Finset.sum_mul_sum]
  have hN2i : Integrable (fun ω => dynR_N S f u τ x₀ x σ T L ω ^ 2) P := by
    simp only [hN2]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => haa j k
  have hEN2 : ∫ ω, dynR_N S f u τ x₀ x σ T L ω ^ 2 ∂P
      = ∑ k ∈ Finset.range (2 ^ L), ∫ ω, a k ω * a k ω ∂P := by
    simp only [hN2]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => haa j k]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum _ fun k _ => haa j k]
    refine Finset.sum_eq_single j (fun k _ hkj => ?_) (fun h => absurd hj h)
    rcases lt_or_gt_of_ne hkj with h | h
    · have := hoff k j h
      rw [← this]; exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    · exact hoff j k h
  have hEN2le : ∫ ω, dynR_N S f u τ x₀ x σ T L ω ^ 2 ∂P
      ≤ B ^ 2 * ∫ ω, dynR_Q S f u τ x₀ x σ T L ω ∂P := by
    rw [hEN2]
    have : ∫ ω, dynR_Q S f u τ x₀ x σ T L ω ∂P
        = ∑ k ∈ Finset.range (2 ^ L), ∫ ω, ‖D k ω‖ ^ 2 ∂P := by
      simp only [hQdef]; exact integral_finsetSum _ fun k _ => hDsq k
    rw [this, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← integral_const_mul]
    refine integral_mono_ae (haa k k) ((hDsq k).const_mul _) ?_
    filter_upwards [hab] with ω h
    have := h k
    have h0 : 0 ≤ B * ‖D k ω‖ := by positivity
    calc a k ω * a k ω = |a k ω| ^ 2 := by rw [sq_abs, sq]
      _ ≤ (B * ‖D k ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = B ^ 2 * ‖D k ω‖ ^ 2 := by ring
  have hMsq : ∀ k, Integrable (fun ω => ‖M k ω‖ ^ 2) P := fun k =>
    dynR_int ((hMs k).norm.pow 2).aestronglyMeasurable ⟨B ^ 2, by
      filter_upwards [hB] with ω h
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (h L k) 2⟩
  have hEN : ∫ ω, dynR_N S f u τ x₀ x σ T L ω ∂P = 0 := by
    simp only [hNdef]
    rw [integral_finsetSum _ fun k _ =>
      dynR_int (has k).aestronglyMeasurable ⟨2 * B ^ 2, by filter_upwards [hab2] with ω h using h k⟩]
    exact Finset.sum_eq_zero fun k _ => hEa k
  have hEQ : ∫ ω, dynR_Q S f u τ x₀ x σ T L ω ∂P ≤ B ^ 2 := by
    have he : dynR_Q S f u τ x₀ x σ T L = fun ω => ‖M (2 ^ L) ω‖ ^ 2 - ‖M 0 ω‖ ^ 2
        - 2 * dynR_N S f u τ x₀ x σ T L ω := funext fun ω => dynR_Q_eq S f u τ x₀ x σ T L ω
    have i1 : Integrable (fun ω => ‖M (2 ^ L) ω‖ ^ 2 - ‖M 0 ω‖ ^ 2) P := (hMsq _).sub (hMsq _)
    have i2 : Integrable (fun ω => 2 * dynR_N S f u τ x₀ x σ T L ω) P := hNi.const_mul 2
    rw [he]
    show ∫ ω, (‖M (2 ^ L) ω‖ ^ 2 - ‖M 0 ω‖ ^ 2 - 2 * dynR_N S f u τ x₀ x σ T L ω) ∂P ≤ B ^ 2
    rw [integral_sub i1 i2, integral_sub (hMsq _) (hMsq _), integral_const_mul, hEN]
    have h1 : ∫ ω, ‖M (2 ^ L) ω‖ ^ 2 ∂P ≤ B ^ 2 := by
      calc ∫ ω, ‖M (2 ^ L) ω‖ ^ 2 ∂P ≤ ∫ _ω, B ^ 2 ∂P := by
            refine integral_mono_ae (hMsq _) (integrable_const _) ?_
            filter_upwards [hB] with ω h
            exact pow_le_pow_left₀ (norm_nonneg _) (h L _) 2
        _ = B ^ 2 := by simp
    have h2 : 0 ≤ ∫ ω, ‖M 0 ω‖ ^ 2 ∂P := integral_nonneg fun ω => by positivity
    linarith
  have hEN2B : ∫ ω, dynR_N S f u τ x₀ x σ T L ω ^ 2 ∂P ≤ B ^ 4 := by
    calc _ ≤ B ^ 2 * ∫ ω, dynR_Q S f u τ x₀ x σ T L ω ∂P := hEN2le
      _ ≤ B ^ 2 * B ^ 2 := by gcongr
      _ = B ^ 4 := by ring
  have hQb : ∀ᵐ ω ∂P, dynR_Q S f u τ x₀ x σ T L ω ^ 2
      ≤ 2 * B ^ 4 + 8 * dynR_N S f u τ x₀ x σ T L ω ^ 2 := by
    filter_upwards [hB] with ω h
    have hq := dynR_Q_eq S f u τ x₀ x σ T L ω
    have hq0 : 0 ≤ dynR_Q S f u τ x₀ x σ T L ω := by
      rw [hQdef]; exact Finset.sum_nonneg fun k _ => by positivity
    have hm1 : ‖M (2 ^ L) ω‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h L _) 2
    have hm0 : 0 ≤ ‖M 0 ω‖ ^ 2 := by positivity
    set Nn := dynR_N S f u τ x₀ x σ T L ω
    have hle : dynR_Q S f u τ x₀ x σ T L ω ≤ B ^ 2 + 2 * |Nn| := by
      rw [hq]; simp only [hM] at hm1 hm0; linarith [neg_abs_le Nn]
    have : dynR_Q S f u τ x₀ x σ T L ω ^ 2 ≤ (B ^ 2 + 2 * |Nn|) ^ 2 :=
      pow_le_pow_left₀ hq0 hle 2
    nlinarith [sq_abs Nn, sq_nonneg (B ^ 2 - 2 * |Nn|)]
  have hQ2i : Integrable (fun ω => dynR_Q S f u τ x₀ x σ T L ω ^ 2) P := by
    refine Integrable.mono' ((integrable_const (2 * B ^ 4)).add (hN2i.const_mul 8))
      (hQi.1.pow 2) ?_
    filter_upwards [hQb] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h
  refine ⟨hQi, hQ2i, ?_⟩
  calc _ ≤ ∫ ω, (2 * B ^ 4 + 8 * dynR_N S f u τ x₀ x σ T L ω ^ 2) ∂P :=
        integral_mono_ae hQ2i ((integrable_const _).add (hN2i.const_mul 8)) hQb
    _ = 2 * B ^ 4 + 8 * ∫ ω, dynR_N S f u τ x₀ x σ T L ω ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (hN2i.const_mul 8)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [integral_const_mul]
    _ ≤ 10 * B ^ 4 := by linarith
theorem dynR_delta_le {τ' : ℝ≥0} (t : ℝ≥0) : delta τ' t ≤ t := by
  unfold delta
  rcases eq_or_ne τ' 0 with h | h
  · simp [h]
  · calc (⌊t / τ'⌋₊ : ℝ≥0) * τ' ≤ (t / τ') * τ' := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = t := div_mul_cancel₀ t h
theorem dynR_pow_small (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop, c / 2 ^ L < ε := by
  have h : Tendsto (fun L : ℕ => c * (1 / 2 : ℝ) ^ L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul c
  filter_upwards [h.eventually (gt_mem_nhds hε)] with L hL
  rwa [one_div, inv_pow, ← div_eq_mul_inv] at hL
theorem dynR_min_sub (a b c : ℝ≥0) (h : a ≤ b) :
    min a c ≤ min b c ∧ ((min b c : ℝ≥0) : ℝ) - (min a c : ℝ≥0) ≤ (b : ℝ) - a := by
  refine ⟨min_le_min_right _ h, ?_⟩
  have h' : (a : ℝ) ≤ b := by exact_mod_cast h
  simp only [NNReal.coe_min]
  rcases le_total (b : ℝ) c with h1 | h1 <;> rcases le_total (a : ℝ) c with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;> linarith
theorem dynR_grid_diff (T : ℝ≥0) (L k : ℕ) :
    ((grid T L (k + 1) : ℝ≥0) : ℝ) - (grid T L k : ℝ≥0) = (T : ℝ) / 2 ^ L := by
  rw [dynR_grid_succ]; push_cast; ring
theorem dynR_lip (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃) {ω : Ω}
    (hω : ω ∈ goodSet S f u τ x) (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) {s s' : ℝ≥0} (hss : s ≤ s')
    (hs' : s' ≤ σ ω) :
    ‖(x s' ω - martC S f u τ x₀ x s' ω) - (x s ω - martC S f u τ x₀ x s ω)‖
      ≤ (K₁ + K₃) * R * ((s' : ℝ) - s) := by
  have e : ∀ t, x t ω - martC S f u τ x₀ x t ω
      = x₀ + ∫ v in Set.Icc (0 : ℝ) t, drift S f u τ x v.toNNReal ω := by
    intro t; rw [x_eq_martC (x₀ := x₀) hω t]; abel
  rw [e, e]
  have hss' : (s : ℝ) ≤ s' := by exact_mod_cast hss
  have hsplit : Set.Icc (0 : ℝ) s' = Set.Icc 0 (s : ℝ) ∪ Set.Ioc (s : ℝ) s' :=
    (Set.Icc_union_Ioc_eq_Icc s.2 hss').symm
  have hdisj : Disjoint (Set.Icc (0 : ℝ) s) (Set.Ioc (s : ℝ) s') :=
    Set.disjoint_left.2 fun v h1 h2 => absurd h1.2 (not_le.2 h2.1)
  have hint' := hω.2 s'
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc (hω.2 s)
    (hint'.mono_set (by rw [hsplit]; exact Set.subset_union_right))]
  rw [show ∀ a b c : EuclideanSpace ℝ (Fin n), (a + (b + c)) - (a + b) = c from
    fun a b c => by abel]
  have hb : ∀ v ∈ Set.Ioc (s : ℝ) s', ‖drift S f u τ x v.toNNReal ω‖ ≤ (K₁ + K₃) * R := by
    intro v hv
    have hv' : v.toNNReal ≤ σ ω := (Real.toNNReal_le_iff_le_coe.2 hv.2).trans hs'
    have h1 := hR _ hv'
    have h2 := hR _ ((dynR_delta_le (τ' := τ) v.toNNReal).trans hv')
    calc _ ≤ K₁ * ‖x v.toNNReal ω‖ + K₃ * ‖x (delta τ v.toNNReal) ω‖ := drift_bound h21 h22 _ _
      _ ≤ K₁ * R + K₃ * R := by
          gcongr
          · exact h21.1.le
          · exact h22.1.le
      _ = _ := by ring
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hb
  rwa [Real.volume_real_Ioc_of_le hss'] at this
theorem dynR_pw (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) {C : ℝ}
    (hC : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0), ‖y‖ ≤ R → t ≤ T →
      ‖Uxx y i t‖ ≤ C)
    {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) (L : ℕ) {η ε : ℝ}
    (hη : 0 < η) (hε0 : 0 ≤ ε)
    (hε : ∀ k < 2 ^ L, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖Uxx (dynX x σ T L k ω + θ • (dynX x σ T L (k + 1) ω - dynX x σ T L k ω))
          (S.r (grid T L k) ω) (grid T L k)
        - Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)‖ ≤ ε) :
    |dynWR S f u τ x₀ x U Ux Uxx σ T L ω|
      ≤ (C * (1 + 1 / η) + 2 * ε) * (((K₁ + K₃) * R * T) ^ 2 / 2 ^ L)
        + (C * η + 2 * ε) * dynR_Q S f u τ x₀ x σ T L ω := by
  have hC0 : 0 ≤ C := by
    have := hC (S.r 0 ω) 0 0 (by simp) bot_le
    exact le_trans (by positivity) this
  have hCF : 0 ≤ (K₁ + K₃) * R := mul_nonneg (add_nonneg H.h21.1.le H.h22.1.le) R.2
  set A := C * (1 + 1 / η) + 2 * ε with hA
  have hA0 : 0 ≤ A := by positivity
  have hk : ∀ k ∈ Finset.range (2 ^ L), |dynWRk S f u τ x₀ x U Ux Uxx σ T L k ω|
      ≤ A * ((K₁ + K₃) * R * ((T : ℝ) / 2 ^ L)) ^ 2
        + (C * η + 2 * ε) * ‖dynR_D S f u τ x₀ x σ T L k ω‖ ^ 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hχ : |dynChi σ T L k ω| ≤ 1 := by unfold dynChi; split_ifs <;> simp
    set i := S.r (grid T L k) ω
    set t := grid T L k
    have htT : t ≤ T := dynR_grid_le T L hk.le
    have hXR : ‖dynX x σ T L k ω‖ ≤ R := hR _ (min_le_right _ _)
    have hstep := dynR_step (V := fun y => U y i t) (V' := fun y => Ux y i t)
      (V'' := fun y => Uxx y i t) (fun y => H.hU.hasFDerivAt_x y i t)
      (fun y => H.hU.hasFDerivAt_xx y i t) (dynX x σ T L k ω) (dynX x σ T L (k + 1) ω)
      (dynM S f u τ x₀ x σ T L k ω) (dynM S f u τ x₀ x σ T L (k + 1) ω)
      (hC i _ t hXR htT) (hε k hk) hη
    beta_reduce at hstep
    have hmin := dynR_min_sub (grid T L k) (grid T L (k + 1)) (σ ω) (dynR_grid_mono T L (Nat.le_succ k))
    have hlip := dynR_lip (x₀ := x₀) H.h21 H.h22 hω hR hmin.1 (min_le_right _ _)
    have ha : ‖(dynX x σ T L (k + 1) ω - dynX x σ T L k ω)
        - (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω)‖
        ≤ (K₁ + K₃) * R * ((T : ℝ) / 2 ^ L) := by
      have heq : (dynX x σ T L (k + 1) ω - dynX x σ T L k ω)
          - (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω)
          = (x (min (grid T L (k + 1)) (σ ω)) ω
              - martC S f u τ x₀ x (min (grid T L (k + 1)) (σ ω)) ω)
            - (x (min (grid T L k) (σ ω)) ω - martC S f u τ x₀ x (min (grid T L k) (σ ω)) ω) := by
        simp only [dynX, dynM]; abel
      rw [heq]
      refine hlip.trans ?_
      gcongr
      exact hmin.2.trans (dynR_grid_diff T L k).le
    have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    unfold dynWRk
    rw [abs_mul]
    calc |dynChi σ T L k ω| * |_| ≤ 1 * |_| := by gcongr
      _ ≤ _ := by
        rw [one_mul]
        refine hstep.trans ?_
        have : ‖dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω‖ ^ 2
            = ‖dynR_D S f u τ x₀ x σ T L k ω‖ ^ 2 := rfl
        rw [this]
        gcongr
  unfold dynWR
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hk).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum]
  simp only [dynR_Q, nsmul_eq_mul]
  push_cast
  field_simp
theorem dynR_eps (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) {ω : Ω}
    (hω : ω ∈ goodSet S f u τ x) (hR : ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ k < 2 ^ L, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖Uxx (dynX x σ T L k ω + θ • (dynX x σ T L (k + 1) ω - dynX x σ T L k ω))
          (S.r (grid T L k) ω) (grid T L k)
        - Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)‖ ≤ ε := by
  obtain ⟨δ, hδ, hδ'⟩ := dynR_uc H.hU.cont_Uxx R T ε hε
  have hu : UniformContinuousOn (fun t => x t ω) (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hω.1.continuousOn
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1 hu δ hδ
  filter_upwards [dynR_pow_small (T : ℝ) hη] with L hL k hk θ hθ
  have hmin := dynR_min_sub (grid T L k) (grid T L (k + 1)) (σ ω)
    (dynR_grid_mono T L (Nat.le_succ k))
  have hs : min (grid T L k) (σ ω) ∈ Set.Icc 0 T := ⟨bot_le, (min_le_right _ _).trans (H.hσT ω)⟩
  have hs' : min (grid T L (k + 1)) (σ ω) ∈ Set.Icc 0 T :=
    ⟨bot_le, (min_le_right _ _).trans (H.hσT ω)⟩
  have hd : dist (min (grid T L (k + 1)) (σ ω)) (min (grid T L k) (σ ω)) < η := by
    rw [NNReal.dist_eq]
    have h0 : (0 : ℝ) ≤ ((min (grid T L (k + 1)) (σ ω) : ℝ≥0) : ℝ) - (min (grid T L k) (σ ω) : ℝ≥0) := by
      have := hmin.1; rw [sub_nonneg]; exact_mod_cast this
    rw [abs_of_nonneg h0]
    exact (hmin.2.trans (dynR_grid_diff T L k).le).trans_lt hL
  have hX : ‖dynX x σ T L (k + 1) ω - dynX x σ T L k ω‖ < δ := by
    have := hη' _ hs' _ hs hd
    rwa [dist_eq_norm] at this
  have hXR : ‖dynX x σ T L k ω‖ ≤ R := hR _ (min_le_right _ _)
  have hXR' : ‖dynX x σ T L (k + 1) ω‖ ≤ R := hR _ (min_le_right _ _)
  set X := dynX x σ T L k ω
  set X' := dynX x σ T L (k + 1) ω
  have hc : ‖X + θ • (X' - X)‖ ≤ R := by
    have : X + θ • (X' - X) = (1 - θ) • X + θ • X' := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [this]
    calc ‖(1 - θ) • X + θ • X'‖ ≤ ‖(1 - θ) • X‖ + ‖θ • X'‖ := norm_add_le _ _
      _ = (1 - θ) * ‖X‖ + θ * ‖X'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2]),
            Real.norm_of_nonneg hθ.1]
      _ ≤ (1 - θ) * R + θ * R := by
          gcongr
          · linarith [hθ.2]
          · exact hθ.1
      _ = R := by ring
  have hcX : ‖X + θ • (X' - X) - X‖ < δ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
    calc θ * ‖X' - X‖ ≤ 1 * ‖X' - X‖ := by gcongr; exact hθ.2
      _ < δ := by rw [one_mul]; exact hX
  exact (hδ' _ _ _ _ hc hXR (dynR_grid_le T L hk.le) hcX).le
theorem dynR_main (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    Tendsto (fun L => ∫ ω, dynWR S f u τ x₀ x U Ux Uxx σ T L ω ∂P) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := dynB_cbound H
  have hC : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0), ‖y‖ ≤ R → t ≤ T →
      ‖Uxx y i t‖ ≤ C₀ := fun i y t hy ht => (hC₀ i y t hy ht).2.2.2
  obtain ⟨B, hB0, hmom⟩ := dynR_moments H
  set CF := (K₁ + K₃) * R * T with hCF
  have hgood : ∀ᵐ ω ∂P, ω ∈ goodSet S f u τ x ∧ ∀ t ≤ σ ω, ‖x t ω‖ ≤ R := by
    filter_upwards [goodSet_ae H.hx, H.hR] with ω h1 h2 using ⟨h1, h2⟩
  have hcrude : ∀ ω, (∀ t ≤ σ ω, ‖x t ω‖ ≤ R) → ∀ L, ∀ k < 2 ^ L, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖Uxx (dynX x σ T L k ω + θ • (dynX x σ T L (k + 1) ω - dynX x σ T L k ω))
          (S.r (grid T L k) ω) (grid T L k)
        - Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)‖ ≤ 2 * C₀ := by
    intro ω hR L k hk θ hθ
    have hXR : ‖dynX x σ T L k ω‖ ≤ R := hR _ (min_le_right _ _)
    have hXR' : ‖dynX x σ T L (k + 1) ω‖ ≤ R := hR _ (min_le_right _ _)
    set X := dynX x σ T L k ω
    set X' := dynX x σ T L (k + 1) ω
    have hc : ‖X + θ • (X' - X)‖ ≤ R := by
      have : X + θ • (X' - X) = (1 - θ) • X + θ • X' := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [this]
      calc ‖(1 - θ) • X + θ • X'‖ ≤ ‖(1 - θ) • X‖ + ‖θ • X'‖ := norm_add_le _ _
        _ = (1 - θ) * ‖X‖ + θ * ‖X'‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2]),
              Real.norm_of_nonneg hθ.1]
        _ ≤ (1 - θ) * R + θ * R := by
            gcongr
            · linarith [hθ.2]
            · exact hθ.1
        _ = R := by ring
    have ht := dynR_grid_le T L hk.le
    calc _ ≤ ‖Uxx (X + θ • (X' - X)) (S.r (grid T L k) ω) (grid T L k)‖
          + ‖Uxx X (S.r (grid T L k) ω) (grid T L k)‖ := by
          have := norm_sub_le (Uxx (X + θ • (X' - X)) (S.r (grid T L k) ω) (grid T L k))
            (Uxx X (S.r (grid T L k) ω) (grid T L k))
          exact this
      _ ≤ C₀ + C₀ := add_le_add (hC _ _ _ hc ht) (hC _ _ _ hXR ht)
      _ = 2 * C₀ := by ring
  have hQ0 : ∀ L ω, 0 ≤ dynR_Q S f u τ x₀ x σ T L ω := fun L ω =>
    Finset.sum_nonneg fun k _ => by positivity
  refine dynR_ui (Y := fun L => dynR_Q S f u τ x₀ x σ T L) (K := 10 * B ^ 4)
    (C := 6 * C₀ * CF ^ 2 + 5 * C₀ + 1) (fun L => ?_) (fun L => (hmom L).1)
    (fun L => (hmom L).2.1) (fun L => (hmom L).2.2)
    (fun L => Eventually.of_forall fun ω => hQ0 L ω) (by positivity) (fun L => ?_) ?_
  · unfold dynWR
    exact integrable_finsetSum _ fun k _ => dynB_int_WRk H L k
  · filter_upwards [hgood] with ω hω
    have h := dynR_pw H hC hω.1 hω.2 L (η := 1) (ε := 2 * C₀) one_pos (by positivity)
      (hcrude ω hω.2 L)
    have hp : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    have hq := hQ0 L ω
    have h1 : CF ^ 2 / 2 ^ L ≤ CF ^ 2 := div_le_self (by positivity) hp
    rw [← hCF] at h
    refine h.trans ?_
    have e : (C₀ * (1 + 1 / 1) + 2 * (2 * C₀)) * (CF ^ 2 / 2 ^ L)
        + (C₀ * 1 + 2 * (2 * C₀)) * dynR_Q S f u τ x₀ x σ T L ω
        = 6 * C₀ * (CF ^ 2 / 2 ^ L) + 5 * C₀ * dynR_Q S f u τ x₀ x σ T L ω := by ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * C₀)
    have h3 : 0 ≤ (6 * C₀ * CF ^ 2 + 1) * dynR_Q S f u τ x₀ x σ T L ω := by positivity
    nlinarith
  · intro η₀ hη₀
    filter_upwards [hgood] with ω hω
    set η := η₀ / (2 * (C₀ + 1)) with hη
    have hηpos : 0 < η := by positivity
    have hCη : C₀ * η ≤ η₀ / 2 := by
      rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    filter_upwards [dynR_eps H hω.1 hω.2 (ε := η₀ / 4) (by positivity),
      dynR_pow_small ((C₀ * (1 + 1 / η) + 2 * (η₀ / 4)) * CF ^ 2) hη₀] with L hL1 hL2
    have h := dynR_pw H hC hω.1 hω.2 L hηpos (by positivity) hL1
    have hq := hQ0 L ω
    rw [← hCF, mul_div_assoc'] at h
    refine h.trans ?_
    have : (C₀ * η + 2 * (η₀ / 4)) * dynR_Q S f u τ x₀ x σ T L ω
        ≤ η₀ * dynR_Q S f u τ x₀ x σ T L ω := by
      gcongr; linarith
    linarith
end You2015.Asymp.Lib


