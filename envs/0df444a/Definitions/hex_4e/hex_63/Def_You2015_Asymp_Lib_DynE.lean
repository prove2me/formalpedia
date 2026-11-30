-- Prove2me | Definitions.hex_4e.hex_63.Def_You2015_Asymp_Lib_DynE
-- name    : You2015_Asymp_Lib_DynE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:25.999237+00:00
-- url     : https://prove2.me/theorems/4e633344-33fd-4c98-9215-efc5f7f36a5e
-- title:
--   Support library for You et al. (2015): Dynkin telescoping — jump errors
-- statement:
--   The expected jump-error part of the telescoping sum tends to $0$ as $L\to\infty$. Each step's error is $O(2^{-2L})$ from $e^{\Delta\Gamma}=I+\Delta\Gamma+O(\Delta^2)$, plus a term present only when the mode changes. The number of mode changes along the grid is integrable uniformly in $L$, and dominated convergence concludes.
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
theorem dynE_E_le {N : ℕ} (h h' : Fin N → ℝ) (a b : Fin N) :
    |h' a - h a - h' b + h b| ≤ if a ≠ b then 2 * ∑ j, |h' j - h j| else 0 := by
  split_ifs with hab
  · have h1 := Finset.single_le_sum (f := fun j => |h' j - h j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ a)
    have h2 := Finset.single_le_sum (f := fun j => |h' j - h j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ b)
    have e : h' a - h a - h' b + h b = (h' a - h a) + -(h' b - h b) := by ring
    rw [e]
    calc |(h' a - h a) + -(h' b - h b)| ≤ |h' a - h a| + |-(h' b - h b)| := abs_add_le _ _
      _ = |h' a - h a| + |h' b - h b| := by rw [abs_neg]
      _ ≤ _ := by linarith
  · push Not at hab; subst hab; simp
theorem dynE_M_le {N : ℕ} (c v : Fin N → ℝ) {A B : ℝ} (hc : ∀ j, |c j| ≤ A)
    (hv : ∀ j, |v j| ≤ B) : |∑ j, c j * v j| ≤ N * (A * B) := by
  calc |∑ j, c j * v j| ≤ ∑ j, |c j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, A * B := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hc j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hc j))
    _ = N * (A * B) := by simp
theorem dynE_sum_ite (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (D : ℕ → ℝ) {Dm : ℝ}
    (hD : ∀ k ∈ s, p k → D k ≤ Dm) :
    ∑ k ∈ s, (if p k then D k else 0) ≤ (s.filter p).card * Dm := by
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ _k ∈ s.filter p, Dm := Finset.sum_le_sum fun k hk => by
        rw [Finset.mem_filter] at hk; exact hD k hk.1 hk.2
    _ = _ := by simp
theorem dynE_dt_eq (T : ℝ≥0) (L : ℕ) : dynDt T L = (T : ℝ) * (1 / 2) ^ L := by
  unfold dynDt; push_cast; rw [one_div, inv_pow]; ring
theorem dynE_dt_tendsto (T : ℝ≥0) : Tendsto (fun L => dynDt T L) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (T : ℝ)
  simp only [mul_zero] at h
  exact h.congr fun L => (dynE_dt_eq T L).symm
theorem dynE_dt_nonneg (T : ℝ≥0) (L : ℕ) : 0 ≤ dynDt T L := by
  unfold dynDt; exact NNReal.coe_nonneg _
theorem dynE_pow_dt (T : ℝ≥0) (L : ℕ) : (2 : ℝ) ^ L * dynDt T L = T := by
  unfold dynDt
  push_cast
  field_simp
theorem dynE_grid_le (T : ℝ≥0) (L k : ℕ) (hk : k ≤ 2 ^ L) : grid T L k ≤ T := by
  unfold grid
  rw [div_le_iff₀ (by positivity)]
  have : (k : ℝ≥0) ≤ 2 ^ L := by exact_mod_cast hk
  calc (k : ℝ≥0) * T ≤ 2 ^ L * T := by gcongr
    _ = T * 2 ^ L := by ring
theorem dynE_grid_dist (T : ℝ≥0) (L k : ℕ) :
    dist (grid T L (k + 1)) (grid T L k) = dynDt T L := by
  rw [NNReal.dist_eq]
  unfold grid dynDt
  push_cast
  rw [abs_of_nonneg (by
    have : (0 : ℝ) ≤ (T : ℝ) / 2 ^ L := by positivity
    have e : ((k : ℝ) + 1) * T / 2 ^ L - k * T / 2 ^ L = T / 2 ^ L := by ring
    linarith)]
  ring
theorem dynE_chi_abs {Ω : Type*} (σ : Ω → ℝ≥0) (T : ℝ≥0) (L k : ℕ) (ω : Ω) :
    0 ≤ dynChi σ T L k ω ∧ dynChi σ T L k ω ≤ 1 := by
  unfold dynChi; split_ifs <;> norm_num
theorem dynE_k_le (S : HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ) (σ : Ω → ℝ≥0) (T : ℝ≥0) (L k : ℕ) (ω : Ω)
    {Ce C : ℝ}
    (hCe : ∀ i j : Fin N, |NormedSpace.exp (dynDt T L • Γ) i j - (if i = j then 1 else 0)
      - dynDt T L * Γ i j| ≤ Ce * dynDt T L ^ 2)
    (hU : ∀ j, |U (dynX x σ T L k ω) j (grid T L k)| ≤ C) :
    |dynWJk S x U σ T L k ω| ≤ N * (Ce * dynDt T L ^ 2 * C) +
      (if S.r (grid T L (k + 1)) ω ≠ S.r (grid T L k) ω then
        2 * ∑ j, |U (dynX x σ T L (k + 1) ω) j (grid T L (k + 1))
          - U (dynX x σ T L k ω) j (grid T L k)| else 0) := by
  unfold dynWJk
  obtain ⟨hc0, hc1⟩ := dynE_chi_abs σ T L k ω
  have hM : |∑ j, (NormedSpace.exp (dynDt T L • Γ) (S.r (grid T L k) ω) j
      - (if S.r (grid T L k) ω = j then 1 else 0) - dynDt T L * Γ (S.r (grid T L k) ω) j)
      * U (dynX x σ T L k ω) j (grid T L k)| ≤ N * (Ce * dynDt T L ^ 2 * C) :=
    dynE_M_le _ _ (fun j => hCe _ j) hU
  have hE := dynE_E_le (fun j => U (dynX x σ T L k ω) j (grid T L k))
    (fun j => U (dynX x σ T L (k + 1) ω) j (grid T L (k + 1)))
    (S.r (grid T L (k + 1)) ω) (S.r (grid T L k) ω)
  rw [abs_mul, abs_of_nonneg hc0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans
    ((abs_add_le _ _).trans (add_le_add hM hE))
theorem dynE_pt (S : HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ) (σ : Ω → ℝ≥0) (T : ℝ≥0) (L : ℕ) (ω : Ω)
    {Ce C Dm : ℝ}
    (hCe : ∀ i j : Fin N, |NormedSpace.exp (dynDt T L • Γ) i j - (if i = j then 1 else 0)
      - dynDt T L * Γ i j| ≤ Ce * dynDt T L ^ 2)
    (hU : ∀ k < 2 ^ L, ∀ j, |U (dynX x σ T L k ω) j (grid T L k)| ≤ C)
    (hD : ∀ k < 2 ^ L, ∑ j, |U (dynX x σ T L (k + 1) ω) j (grid T L (k + 1))
          - U (dynX x σ T L k ω) j (grid T L k)| ≤ Dm) :
    |dynWJ S x U σ T L ω| ≤ N * (Ce * C) * T * dynDt T L + chg S.r T L ω * (2 * Dm) := by
  classical
  unfold dynWJ
  calc _ ≤ ∑ k ∈ Finset.range (2 ^ L), |dynWJk S x U σ T L k ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (2 ^ L), (N * (Ce * dynDt T L ^ 2 * C) +
        (if S.r (grid T L (k + 1)) ω ≠ S.r (grid T L k) ω then
        2 * ∑ j, |U (dynX x σ T L (k + 1) ω) j (grid T L (k + 1))
          - U (dynX x σ T L k ω) j (grid T L k)| else 0)) :=
        Finset.sum_le_sum fun k hk => dynE_k_le S x U σ T L k ω hCe
          (hU k (Finset.mem_range.1 hk))
    _ = 2 ^ L * (N * (Ce * dynDt T L ^ 2 * C)) + ∑ k ∈ Finset.range (2 ^ L),
        (if S.r (grid T L (k + 1)) ω ≠ S.r (grid T L k) ω then
        2 * ∑ j, |U (dynX x σ T L (k + 1) ω) j (grid T L (k + 1))
          - U (dynX x σ T L k ω) j (grid T L k)| else 0) := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ N * (Ce * C) * T * dynDt T L + chg S.r T L ω * (2 * Dm) := by
        gcongr ?_ + ?_
        · have e := dynE_pow_dt T L
          have : (2 : ℝ) ^ L * (N * (Ce * dynDt T L ^ 2 * C))
              = N * (Ce * C) * ((2 : ℝ) ^ L * dynDt T L) * dynDt T L := by ring
          rw [this, e]
        · unfold chg
          refine (dynE_sum_ite (Dm := 2 * Dm) _ _ _ fun k hk _ => ?_).trans (le_of_eq ?_)
          · have := hD k (Finset.mem_range.1 hk); linarith
          · congr 3
theorem dynE_main (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    Tendsto (fun L => ∫ ω, dynWJ S x U σ T L ω ∂P) atTop (𝓝 0) := by
  obtain ⟨Ce, hCe0, hCe⟩ := expm_approx H.hΓ
  obtain ⟨C, hC0, hC⟩ := dynB_cbound H
  set G : Ω → ℝ≥0∞ := fun ω => ⨆ L, (chg S.r T L ω : ℝ≥0∞) with hGdef
  have hGm : Measurable G := Measurable.iSup (jmp_chg_meas S T)
  have hmono : Monotone (fun n ω => (chg S.r T n ω : ℝ≥0∞)) := fun a b hab ω =>
    Nat.cast_le.mpr (chg_mono S T ω hab)
  have hGlt : ∫⁻ ω, G ω ∂P < ⊤ := by
    obtain ⟨C', hC', hle⟩ := chg_lint_le H.hΓ S T
    rw [hGdef, lintegral_iSup (jmp_chg_meas S T) hmono]
    exact lt_of_le_of_lt (iSup_le hle) hC'
  have hGfin : ∀ᵐ ω ∂P, G ω < ⊤ := ae_lt_top hGm hGlt.ne
  have hchgG : ∀ ω, G ω < ⊤ → ∀ L, (chg S.r T L ω : ℝ) ≤ (G ω).toReal := fun ω hω L => by
    have h1 : (chg S.r T L ω : ℝ≥0∞) ≤ G ω := le_iSup (fun L => (chg S.r T L ω : ℝ≥0∞)) L
    have := ENNReal.toReal_mono hω.ne h1
    simpa using this
  have hΔev : ∀ᶠ L in atTop, dynDt T L ≤ 1 :=
    (dynE_dt_tendsto T).eventually (ge_mem_nhds one_pos)
  have hgood : ∀ᵐ ω ∂P, (∀ t ≤ σ ω, ‖x t ω‖ ≤ R) ∧ Continuous (fun t => x t ω) ∧ G ω < ⊤ := by
    filter_upwards [H.hR, H.hx.cont, hGfin] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have hUb : ∀ ω, (∀ t ≤ σ ω, ‖x t ω‖ ≤ R) → ∀ L k, k ≤ 2 ^ L → ∀ j,
      |U (dynX x σ T L k ω) j (grid T L k)| ≤ C :=
    fun ω hR L k hk j => (hC j _ _ (hR _ (min_le_right _ _)) (dynE_grid_le T L k hk)).1
  have hpt : ∀ ω, (∀ t ≤ σ ω, ‖x t ω‖ ≤ R) → ∀ L, dynDt T L ≤ 1 → ∀ Dm : ℝ,
      (∀ k < 2 ^ L, ∑ j, |U (dynX x σ T L (k + 1) ω) j (grid T L (k + 1))
          - U (dynX x σ T L k ω) j (grid T L k)| ≤ Dm) →
      |dynWJ S x U σ T L ω| ≤ N * (Ce * C) * T * dynDt T L + chg S.r T L ω * (2 * Dm) :=
    fun ω hR L hΔ Dm hD => dynE_pt S x U σ T L ω
      (fun i j => hCe _ (dynE_dt_nonneg T L) hΔ i j) (fun k hk => hUb ω hR L k hk.le) hD
  have hDC : ∀ ω, (∀ t ≤ σ ω, ‖x t ω‖ ≤ R) → ∀ L, ∀ k < 2 ^ L,
      ∑ j, |U (dynX x σ T L (k + 1) ω) j (grid T L (k + 1))
          - U (dynX x σ T L k ω) j (grid T L k)| ≤ N * (2 * C) := fun ω hR L k hk => by
    calc _ ≤ ∑ _j : Fin N, 2 * C := Finset.sum_le_sum fun j _ => by
          have h1 := hUb ω hR L (k + 1) hk j
          have h2 := hUb ω hR L k hk.le j
          exact (abs_sub _ _).trans (by linarith)
      _ = _ := by simp
  set bound : Ω → ℝ := fun ω => N * (Ce * C) * T + (G ω).toReal * (2 * (N * (2 * C)))
    with hbound
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := atTop)
    (F := fun L ω => dynWJ S x U σ T L ω) (f := fun _ => (0 : ℝ)) bound ?_ ?_ ?_ ?_
  · simpa using hlim
  · exact Eventually.of_forall fun L =>
      (integrable_finset_sum (Finset.range (2 ^ L)) fun k _ => dynB_int_WJk H L k).aestronglyMeasurable
  · filter_upwards [hΔev] with L hΔ
    filter_upwards [hgood] with ω hω
    rw [Real.norm_eq_abs]
    refine (hpt ω hω.1 L hΔ _ (hDC ω hω.1 L)).trans ?_
    simp only [hbound]
    gcongr ?_ + ?_
    · exact mul_le_of_le_one_right (by positivity) hΔ
    · exact mul_le_mul_of_nonneg_right (hchgG ω hω.2.2 L) (by positivity)
  · exact (integrable_const _).add
      ((integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hGlt.ne).mul_const _)
  · filter_upwards [hgood, chg_ae_bdd H.hΓ S T] with ω hω hKω
    obtain ⟨K, hK⟩ := hKω
    rw [Metric.tendsto_nhds]
    intro ε hε
    set hh : ℝ≥0 → Fin N → ℝ := fun t j => U (x (min t (σ ω)) ω) j t with hhdef
    have hcont : Continuous hh := continuous_pi fun j =>
      (H.hU.cont_U j).comp (((hω.2.1).comp (continuous_id.min continuous_const)).prodMk
        continuous_id)
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0 : ℝ≥0) T)
      hcont.continuousOn
    set η : ℝ := ε / (4 * ((K : ℝ) + 1) * ((N : ℝ) + 1)) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc η hηpos
    have hKη : (K : ℝ) * (2 * (N * η)) ≤ ε / 2 := by
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have e : (K : ℝ) * (2 * (N * η)) = ε / 2 * ((K * N) / (((K : ℝ) + 1) * ((N : ℝ) + 1))) := by
        rw [hη]; field_simp; ring
      rw [e]
      have : (K : ℝ) * N / ((K + 1) * (N + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      calc ε / 2 * ((K * N) / (((K : ℝ) + 1) * ((N : ℝ) + 1))) ≤ ε / 2 * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have hc := ((dynE_dt_tendsto T).const_mul ((N : ℝ) * (Ce * C) * T))
    rw [mul_zero] at hc
    filter_upwards [hΔev, (dynE_dt_tendsto T).eventually (gt_mem_nhds hδ),
      hc.eventually (gt_mem_nhds (half_pos hε))] with L hΔ hΔδ hcε
    rw [Real.dist_eq, sub_zero]
    have hD : ∀ k < 2 ^ L, ∑ j, |U (dynX x σ T L (k + 1) ω) j (grid T L (k + 1))
        - U (dynX x σ T L k ω) j (grid T L k)| ≤ N * η := fun k hk => by
      calc _ ≤ ∑ _j : Fin N, η := Finset.sum_le_sum fun j _ => by
            have h1 := dist_le_pi_dist (hh (grid T L (k + 1))) (hh (grid T L k)) j
            have h2 := hδ' (grid T L (k + 1)) ⟨by positivity, dynE_grid_le T L (k + 1) hk⟩
              (grid T L k) ⟨by positivity, dynE_grid_le T L k hk.le⟩
              (by rw [dynE_grid_dist]; exact hΔδ)
            rw [Real.dist_eq] at h1
            exact h1.trans h2.le
        _ = _ := by simp
    have h1 := hpt ω hω.1 L hΔ _ hD
    have h2 : (chg S.r T L ω : ℝ) * (2 * (N * η)) ≤ K * (2 * (N * η)) := by
      gcongr; exact_mod_cast hK L
    linarith
end You2015.Asymp.Lib


