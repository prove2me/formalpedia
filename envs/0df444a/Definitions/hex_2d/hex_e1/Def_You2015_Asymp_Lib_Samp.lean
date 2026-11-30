-- Prove2me | Definitions.hex_2d.hex_e1.Def_You2015_Asymp_Lib_Samp
-- name    : You2015_Asymp_Lib_Samp
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:02:33.071051+00:00
-- url     : https://prove2.me/theorems/2de1d7d9-154e-5dcd-92bd-a72ece14d452
-- title:
--   Support library for You et al. (2015): sampling-error estimates and exit times
-- statement:
--   Exit-time and sampling-error estimates for a solution $x$ of the sampled-data hybrid SDE of You, Liu, Lu, Mao and Qiu (2015), with sampling instants $\delta_t=\lfloor t/\tau\rfloor\tau$ and $0<\tau\le 1/(4K_3)$:
--
--   1. $x(0)=x_0$ almost surely; the truncated exit time $\sigma_{R,T}=\inf\{t:|x(t)|\ge R\}\wedge T$ is a stopping time, the path stays in the ball of radius $R$ before it when $|x_0|<R$, and $\sigma_{R,T}=T$ for all large $R$ almost surely;
--   2. (stopped sampling estimate) for a stopping time $\sigma\le T$ before which $|x|\le R$,
--   $$\mathbb E\int_0^{\sigma}|x(s)-x(\delta_s)|^2\,ds\le\kappa\,\mathbb E\int_0^{\sigma}|x(s)|^2\,ds,\qquad \kappa=\frac{2\tau\big(2\tau(K_1^2+2K_3^2)+K_2^2\big)}{1-8\tau^2K_3^2};$$
--   3. the same bound on $[0,\infty)$ without stopping.
--
--   These are the key estimates in the proofs of Lemma 3.4 and Theorem 3.2 of the paper.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_fd.hex_ea.Def_You2015_Asymp_Lib_Mart
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace You2015.Asymp.Lib
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
section Samp
variable {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
  {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
  {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
  {K₁ K₂ K₃ : ℝ} {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
  {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
theorem samp_prog_meas {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ}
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
theorem samp_stop_meas {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} (hσ : IsStop 𝓕 σ) :
    Measurable σ :=
  measurable_of_Iic (fun t => 𝓕.le t _ (hσ t))
theorem samp_martC_meas (hx : IsSol S f u g τ x₀ x J) :
    Measurable (fun q : ℝ≥0 × Ω => martC S f u τ x₀ x q.1 q.2) :=
  measurable_uncurry_of_continuous_of_measurable (fun ω => martC_cont ω)
    (fun t => ((martC_adapted hx t).mono (S.𝓕.le t)).measurable)
noncomputable def sampDy (j : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ j⌋₊ : ℝ≥0) / 2 ^ j
theorem samp_dy_le (j : ℕ) (t : ℝ≥0) : sampDy j t ≤ t := by
  unfold sampDy
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)
theorem samp_tendsto_dy (t : ℝ≥0) : Tendsto (fun j => sampDy j t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hlow : ∀ j : ℕ, (t : ℝ) - 1 / 2 ^ j ≤ (sampDy j t : ℝ) := by
    intro j
    have h1 := Nat.lt_floor_add_one (t * 2 ^ j)
    have h1' : (t : ℝ) * 2 ^ j < (⌊t * 2 ^ j⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    have h2 : (sampDy j t : ℝ) = (⌊t * 2 ^ j⌋₊ : ℝ) / 2 ^ j := by
      unfold sampDy; push_cast; rfl
    rw [h2, le_div_iff₀ (by positivity), sub_mul, one_div, inv_mul_cancel₀ (by positivity)]
    linarith
  have hup : ∀ j : ℕ, (sampDy j t : ℝ) ≤ t := fun j => by exact_mod_cast samp_dy_le j t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have he : (fun j : ℕ => (1 / 2 : ℝ) ^ j) = fun j => 1 / 2 ^ j := by
    funext j; rw [one_div_pow]
  rw [he] at h
  simpa using (tendsto_const_nhds (x := (t : ℝ))).sub h
theorem samp_meas_of_ae (S : HybridSetup P m N Γ r₀) {t : ℝ≥0} {A B Z : Set Ω}
    (hB : MeasurableSet[S.𝓕 t] B) (hZ : P Z = 0) (h : ∀ ω ∉ Z, ω ∈ A ↔ ω ∈ B) :
    MeasurableSet[S.𝓕 t] A := by
  have hZt : MeasurableSet[S.𝓕 t] Z := S.𝓕.mono zero_le _ (S.usual.2 Z hZ)
  have hAZ : MeasurableSet[S.𝓕 t] (A ∩ Z) :=
    S.𝓕.mono zero_le _ (S.usual.2 _ (measure_mono_null Set.inter_subset_right hZ))
  have heq : A = (B \ Z) ∪ (A ∩ Z) := by
    ext ω
    by_cases hω : ω ∈ Z
    · simp [hω]
    · simp [hω, h ω hω]
  rw [heq]
  exact (hB.diff hZt).union hAZ
theorem samp_hitT_mem {R T : ℝ≥0} {ω : Ω} (hc : Continuous fun t => x t ω) :
    hitT x R T ω ∈ ({t : ℝ≥0 | (R : ℝ) ≤ ‖x t ω‖} ∪ {T}) := by
  unfold hitT
  apply IsClosed.csInf_mem
  · exact (isClosed_le continuous_const (continuous_norm.comp hc)).union isClosed_singleton
  · exact ⟨T, Or.inr rfl⟩
  · exact OrderBot.bddBelow _
theorem samp_hitT_le_of {R T : ℝ≥0} {ω : Ω} {s : ℝ≥0} (hs : (R : ℝ) ≤ ‖x s ω‖) :
    hitT x R T ω ≤ s :=
  csInf_le (OrderBot.bddBelow _) (Or.inl hs)
theorem samp_lt_of_lt_hitT {R T : ℝ≥0} {ω : Ω} {s : ℝ≥0} (hs : s < hitT x R T ω) :
    ‖x s ω‖ < R := by
  by_contra h
  exact absurd (samp_hitT_le_of (T := T) (not_lt.1 h)) (not_le.2 hs)
theorem x_zero_ae (hx : IsSol S f u g τ x₀ x J) : ∀ᵐ ω ∂P, x 0 ω = x₀ := by
  have hJ0 : ∀ k, J k 0 =ᵐ[P] 0 := fun k => ito_zero_ae S.brownian (hx.ito k)
  filter_upwards [hx.eq 0, ae_all_iff.2 hJ0] with ω h1 h2
  have hvol : (volume.restrict (Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ))) = 0 := by
    rw [Measure.restrict_eq_zero]; simp
  rw [h1.2, hvol]
  simp [h2]
theorem hitT_le (R T : ℝ≥0) (ω : Ω) : hitT x R T ω ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inr rfl)
theorem hitT_isStop (hx : IsSol S f u g τ x₀ x J) (R T : ℝ≥0) : IsStop S.𝓕 (hitT x R T) := by
  intro t
  set Z : Set Ω := {ω | ¬ Continuous fun s => x s ω} with hZdef
  have hZ : P Z = 0 := ae_iff.1 hx.cont
  set D : Set ℝ≥0 := {q | q ≤ t ∧ ∃ k j : ℕ, q = (k : ℝ≥0) / 2 ^ j} with hDdef
  have hDc : D.Countable := by
    refine (Set.countable_range (fun p : ℕ × ℕ => (p.1 : ℝ≥0) / 2 ^ p.2)).mono ?_
    rintro q ⟨-, k, j, rfl⟩
    exact ⟨(k, j), rfl⟩
  set gsup : Ω → ℝ≥0∞ := fun ω => ⨆ q ∈ D, ‖x q ω‖ₑ with hgdef
  have hgm : Measurable[S.𝓕 t] gsup := by
    refine Measurable.biSup (mδ := S.𝓕 t) D hDc (fun q hq => ?_)
    have h1 : StronglyMeasurable[S.𝓕 q] (x q) := hx.prog.stronglyAdapted q
    have h2 : Measurable[S.𝓕 t] (x q) := (h1.mono (S.𝓕.mono hq.1)).measurable
    exact @Measurable.comp Ω (EuclideanSpace ℝ (Fin n)) ℝ≥0∞ (S.𝓕 t) _ _ (fun v => ‖v‖ₑ) (x q)
      measurable_enorm h2
  set B : Set Ω := {ω | T ≤ t} ∪ gsup ⁻¹' Set.Ici (R : ℝ≥0∞) with hBdef
  have hB : MeasurableSet[S.𝓕 t] B := by
    refine MeasurableSet.union ?_ (hgm measurableSet_Ici)
    by_cases hT : T ≤ t
    · simp [hT]
    · simp [hT]
  refine samp_meas_of_ae S hB hZ (fun ω hω => ?_)
  have hc : Continuous fun s => x s ω := by simpa [hZdef] using hω
  simp only [Set.mem_ofPred_eq, hBdef, Set.mem_union, Set.mem_preimage, Set.mem_Ici]
  constructor
  · intro hle
    by_cases hT : T ≤ t
    · exact Or.inl hT
    · right
      have hmem := samp_hitT_mem (R := R) (T := T) hc
      rcases hmem with hA | hTT
      · have hA' : (R : ℝ) ≤ ‖x (hitT x R T ω) ω‖ := hA
        set h0 := hitT x R T ω
        have hRle : (R : ℝ≥0∞) ≤ ‖x h0 ω‖ₑ := by
          rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hA'
        refine hRle.trans ?_
        have htend : Tendsto (fun j => ‖x (sampDy j h0) ω‖ₑ) atTop (𝓝 ‖x h0 ω‖ₑ) :=
          ((continuous_enorm.comp hc).tendsto h0).comp (samp_tendsto_dy h0)
        refine le_of_tendsto' htend (fun j => ?_)
        have hmemD : sampDy j h0 ∈ D :=
          ⟨(samp_dy_le j h0).trans hle, ⌊h0 * 2 ^ j⌋₊, j, rfl⟩
        exact le_iSup₂ (f := fun q (_ : q ∈ D) => ‖x q ω‖ₑ) (sampDy j h0) hmemD
      · exact absurd ((show hitT x R T ω = T from hTT) ▸ hle) hT
  · rintro (hT | hg)
    · exact (hitT_le R T ω).trans hT
    · obtain ⟨s, hs, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
        ⟨0, zero_le, zero_le⟩ (continuous_norm.comp hc).continuousOn
      have hsup : gsup ω ≤ ‖x s ω‖ₑ := by
        refine iSup₂_le (fun q hq => ?_)
        have := hmax ⟨zero_le, hq.1⟩
        simp only [Function.comp, Set.mem_ofPred_eq] at this
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal this
      have h2 : (R : ℝ≥0∞) ≤ ‖x s ω‖ₑ := hg.trans hsup
      have h3 : (R : ℝ) ≤ ‖x s ω‖ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at h2
        exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h2
      exact (samp_hitT_le_of h3).trans hs.2
theorem hitT_bound (hx : IsSol S f u g τ x₀ x J) {R : ℝ≥0} (hR : ‖x₀‖ < R) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ hitT x R T ω, ‖x t ω‖ ≤ R := by
  filter_upwards [hx.cont, x_zero_ae hx] with ω hc h0 t ht
  by_cases hh : hitT x R T ω = 0
  · have : t = 0 := le_antisymm (ht.trans hh.le) zero_le
    subst this
    rw [h0]; exact hR.le
  · have hsub : Set.Ico 0 (hitT x R T ω) ⊆ {s : ℝ≥0 | ‖x s ω‖ ≤ R} :=
      fun s hs => (samp_lt_of_lt_hitT hs.2).le
    have hcl : IsClosed {s : ℝ≥0 | ‖x s ω‖ ≤ R} :=
      isClosed_le (continuous_norm.comp hc) continuous_const
    have := closure_minimal hsub hcl
    rw [closure_Ico (Ne.symm hh)] at this
    exact this ⟨zero_le, ht⟩
theorem hitT_eventually (hx : IsSol S f u g τ x₀ x J) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ R₀ : ℝ≥0, ∀ R ≥ R₀, hitT x R T ω = T := by
  filter_upwards [hx.cont] with ω hc
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (continuous_norm.comp hc).continuousOn
  refine ⟨(C + 1).toNNReal, fun R hR => le_antisymm (hitT_le R T ω) ?_⟩
  unfold hitT
  refine le_csInf ⟨T, Or.inr rfl⟩ ?_
  rintro b (hb | hb)
  · by_contra hbT
    have hbT' : b ≤ T := (not_le.1 hbT).le
    have h1 := hC b ⟨zero_le, hbT'⟩
    simp only [Function.comp, norm_norm] at h1
    have h2 : (C + 1).toNNReal ≤ R := hR
    have h3 : C + 1 ≤ (R : ℝ) := by
      have := Real.le_coe_toNNReal (C + 1)
      exact this.trans (by exact_mod_cast h2)
    have hb' : (R : ℝ) ≤ ‖x b ω‖ := hb
    linarith
  · exact le_of_eq hb.symm
theorem samp_sq_add (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]; push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]
theorem samp_cs {A : Set ℝ} {h : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict A)) :
    (∫⁻ z in A, h z) ^ 2 ≤ volume A * ∫⁻ z in A, h z ^ 2 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hpq hh
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    one_mul] at h1
  have h2 : ∀ z, h z ^ (2 : ℝ) = h z ^ (2 : ℕ) := fun z => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [h2] at h1
  calc (∫⁻ z in A, h z) ^ 2
      ≤ ((∫⁻ z in A, h z ^ 2) ^ (1 / 2 : ℝ) * volume A ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = volume A * ∫⁻ z in A, h z ^ 2 := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (volume A ^ (1 / 2 : ℝ)),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num; ring
theorem samp_delta_le {τ : ℝ≥0} (t : ℝ≥0) : delta τ t ≤ t := by
  unfold delta
  rcases eq_or_ne τ 0 with h | h
  · simp [h]
  · calc (⌊t / τ⌋₊ : ℝ≥0) * τ ≤ (t / τ) * τ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = t := div_mul_cancel₀ t h
theorem samp_delta_gt {τ : ℝ≥0} (hτ : 0 < τ) (t : ℝ≥0) : (t : ℝ) < delta τ t + τ := by
  unfold delta
  have h1 : t / τ < (⌊t / τ⌋₊ : ℝ≥0) + 1 := by exact_mod_cast Nat.lt_floor_add_one (t / τ)
  have h2 : t < ((⌊t / τ⌋₊ : ℝ≥0) + 1) * τ := (div_lt_iff₀ hτ).1 h1
  have h3 : (t : ℝ) < (((⌊t / τ⌋₊ : ℝ≥0) + 1) * τ : ℝ≥0) := by exact_mod_cast h2
  push_cast at h3 ⊢
  linarith
theorem samp_measurable_delta (τ : ℝ≥0) : Measurable (delta τ) := by
  unfold delta
  exact ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0))).comp
    (measurable_id.div_const τ).nat_floor).mul_const τ
theorem samp_swap {τ : ℝ≥0} (hτ : 0 < τ) (c : ℝ) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ v in Set.Ico (0 : ℝ) c, ∫⁻ z in Set.Ioc ((delta τ v.toNNReal : ℝ≥0) : ℝ) v.toNNReal, k z
      ≤ ENNReal.ofReal τ * ∫⁻ z in Set.Ico (0 : ℝ) c, k z := by
  set E : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ico (0 : ℝ) c ∧
    p.2 ∈ Set.Ioc ((delta τ p.1.toNNReal : ℝ≥0) : ℝ) p.1.toNNReal} with hEdef
  have hdm : Measurable (fun v : ℝ => ((delta τ v.toNNReal : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp ((samp_measurable_delta τ).comp measurable_real_toNNReal)
  have htm : Measurable (fun v : ℝ => ((v.toNNReal : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp measurable_real_toNNReal
  have hE : MeasurableSet E := by
    refine ((measurableSet_Ico.preimage measurable_fst)).inter ?_
    exact (measurableSet_lt (hdm.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (htm.comp measurable_fst))
  have heq : ∫⁻ v in Set.Ico (0 : ℝ) c, ∫⁻ z in Set.Ioc ((delta τ v.toNNReal : ℝ≥0) : ℝ)
      v.toNNReal, k z = ∫⁻ v, ∫⁻ z, E.indicator (fun p => k p.2) (v, z) := by
    rw [← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ Set.Ico (0 : ℝ) c
    · rw [Set.indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ Set.Ioc ((delta τ v.toNNReal : ℝ≥0) : ℝ) v.toNNReal
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show (v, z) ∈ E from ⟨hv, hz⟩)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz h.2)]
    · rw [Set.indicator_of_notMem hv]
      symm
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z => ?_)
      exact Set.indicator_of_notMem (fun h => hv h.1) _
  rw [heq, lintegral_lintegral_swap (f := fun v z => E.indicator (fun p => k p.2) (v, z))
    ((hk.comp measurable_snd).indicator hE).aemeasurable]
  have hpt : ∀ z, ∫⁻ v, E.indicator (fun p => k p.2) (v, z) ≤
      ENNReal.ofReal τ * (Set.Ico (0 : ℝ) c).indicator k z := by
    intro z
    calc ∫⁻ v, E.indicator (fun p => k p.2) (v, z)
        ≤ ∫⁻ v, (Set.Ico z (z + τ)).indicator (fun _ => (Set.Ico (0 : ℝ) c).indicator k z) v := by
          refine lintegral_mono fun v => ?_
          by_cases hv : (v, z) ∈ E
          · obtain ⟨⟨hv0, hvc⟩, hz1, hz2⟩ := hv
            have hvv : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hv0
            rw [hvv] at hz2
            have hd := samp_delta_gt hτ v.toNNReal
            rw [hvv] at hd
            have hz0 : 0 ≤ z := le_trans (NNReal.coe_nonneg _) hz1.le
            rw [Set.indicator_of_mem (show (v, z) ∈ E from ⟨⟨hv0, hvc⟩, hz1, by rw [hvv]; exact hz2⟩),
              Set.indicator_of_mem (show v ∈ Set.Ico z (z + τ) from ⟨hz2, by linarith⟩),
              Set.indicator_of_mem (show z ∈ Set.Ico (0 : ℝ) c from ⟨hz0, by linarith⟩)]
          · rw [Set.indicator_of_notMem hv]; exact zero_le
      _ = ENNReal.ofReal τ * (Set.Ico (0 : ℝ) c).indicator k z := by
          rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
          ring_nf
  calc ∫⁻ z, ∫⁻ v, E.indicator (fun p => k p.2) (v, z)
      ≤ ∫⁻ z, ENNReal.ofReal τ * (Set.Ico (0 : ℝ) c).indicator k z := lintegral_mono hpt
    _ = ENNReal.ofReal τ * ∫⁻ z in Set.Ico (0 : ℝ) c, k z := by
      rw [lintegral_const_mul _ (hk.indicator measurableSet_Ico), lintegral_indicator measurableSet_Ico]
theorem samp_absorb {I J : ℝ≥0∞} {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hI : I < ⊤) (hJ : J < ⊤)
    (h : I ≤ ENNReal.ofReal α * J + ENNReal.ofReal β * I) :
    I ≤ ENNReal.ofReal (α / (1 - β)) * J := by
  have hr : I.toReal ≤ α * J.toReal + β * I.toReal := by
    have := ENNReal.toReal_mono (by finiteness) h
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα, ENNReal.toReal_ofReal hβ0] at this
  have h1β : 0 < 1 - β := by linarith
  have hr2 : I.toReal ≤ α / (1 - β) * J.toReal := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1β]; nlinarith
  rw [← ENNReal.ofReal_toReal hI.ne, ← ENNReal.ofReal_toReal hJ.ne,
    ← ENNReal.ofReal_mul (div_nonneg hα h1β.le)]
  exact ENNReal.ofReal_le_ofReal hr2
theorem samp_ofReal_mul_sq {E : Type*} [NormedAddCommGroup E] {a : ℝ} (ha : 0 ≤ a) (y : E) :
    ENNReal.ofReal (a * ‖y‖ ^ 2) = ENNReal.ofReal a * ‖y‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
theorem samp_meas_stopInt {G : ℝ → Ω → ℝ≥0∞} (hG : Measurable (fun z : ℝ × Ω => G z.1 z.2))
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    Measurable (fun ω => ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), G v ω) := by
  have hset : MeasurableSet {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < (σ p.1 : ℝ)} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp (hσ.comp measurable_fst)))
  have hG' : Measurable (fun p : Ω × ℝ => G p.2 p.1) := hG.comp measurable_swap
  have heq : (fun ω => ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), G v ω) = fun ω =>
      ∫⁻ v, Set.indicator {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < (σ p.1 : ℝ)}
        (fun p => G p.2 p.1) (ω, v) := by
    funext ω
    rw [← lintegral_indicator measurableSet_Ico]
    congr 1
  rw [heq]
  exact (hG'.indicator hset).lintegral_prod_right'
theorem samp_sum_enorm_sq {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] (v : ι → E) :
    ∑ k, ‖v k‖ₑ ^ 2 = ENNReal.ofReal (∑ k, ‖v k‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
theorem samp_path (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃) (hτ : 0 < τ)
    {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (hxm : Measurable (fun q : ℝ≥0 × Ω => x q.1 q.2))
    (s : ℝ≥0) :
    ‖x s ω - x (delta τ s) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * τ) * (∫⁻ z in Set.Ioc ((delta τ s : ℝ≥0) : ℝ) s,
          (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2
            + ENNReal.ofReal (4 * K₃ ^ 2) * ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ₑ ^ 2))
      + 2 * ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x (delta τ s) ω‖ₑ ^ 2 := by
  set d := delta τ s with hddef
  have hd : d ≤ s := samp_delta_le s
  have hint := hω.2 s
  have hsplit : ∫ z in Set.Icc (0 : ℝ) s, drift S f u τ x z.toNNReal ω =
      (∫ z in Set.Icc (0 : ℝ) d, drift S f u τ x z.toNNReal ω) +
        ∫ z in Set.Ioc (d : ℝ) s, drift S f u τ x z.toNNReal ω := by
    rw [← setIntegral_union (Set.disjoint_left.2 fun z h1 h2 => not_lt.2 h1.2 h2.1)
      measurableSet_Ioc (hint.mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast hd)))
      (hint.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (NNReal.coe_nonneg d)
        le_rfl))), Set.Icc_union_Ioc_eq_Icc (NNReal.coe_nonneg d) (by exact_mod_cast hd)]
  have he : x s ω - x d ω = (∫ z in Set.Ioc (d : ℝ) s, drift S f u τ x z.toNNReal ω) +
      (martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω) := by
    have h1 := x_eq_martC (x₀ := x₀) hω s
    have h2 := x_eq_martC (x₀ := x₀) hω d
    rw [h1, h2, hsplit]; abel
  have hxs : Measurable (fun z : ℝ => x z.toNNReal ω) :=
    hxm.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hxd : Measurable (fun z : ℝ => x (delta τ z.toNNReal) ω) :=
    hxm.comp (((samp_measurable_delta τ).comp measurable_real_toNNReal).prodMk measurable_const)
  set b : ℝ → ℝ := fun z => K₁ * ‖x z.toNNReal ω‖ + K₃ * ‖x (delta τ z.toNNReal) ω‖ with hbdef
  have hbm : Measurable b :=
    (hxs.norm.const_mul K₁).add (hxd.norm.const_mul K₃)
  have hFb : ∀ z : ℝ, ‖drift S f u τ x z.toNNReal ω‖ ≤ b z := fun z => drift_bound h21 h22 _ _
  have hI : ‖∫ z in Set.Ioc (d : ℝ) s, drift S f u τ x z.toNNReal ω‖ₑ ≤
      ∫⁻ z in Set.Ioc (d : ℝ) s, ENNReal.ofReal (b z) :=
    (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hFb z))
  have hcs := samp_cs (A := Set.Ioc (d : ℝ) s) (h := fun z => ENNReal.ofReal (b z))
    (ENNReal.measurable_ofReal.comp hbm).aemeasurable
  have hvol : volume (Set.Ioc (d : ℝ) s) ≤ ENNReal.ofReal τ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by have := samp_delta_gt hτ s; rw [← hddef] at this; linarith)
  have hK1 : 0 < K₁ := h21.1
  have hK3 : 0 < K₃ := h22.1
  have hpt : ∀ z : ℝ, ENNReal.ofReal (b z) ^ 2 ≤
      ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2
        + ENNReal.ofReal (4 * K₃ ^ 2) * ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ₑ ^ 2 := by
    intro z
    have hb0 : 0 ≤ b z := (norm_nonneg _).trans (hFb z)
    rw [← ENNReal.ofReal_pow hb0, ← samp_ofReal_mul_sq (by positivity),
      ← samp_ofReal_mul_sq (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hy : ‖x (delta τ z.toNNReal) ω‖ ≤
        ‖x z.toNNReal ω‖ + ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ := by
      have := norm_sub_le (x z.toNNReal ω) (x z.toNNReal ω - x (delta τ z.toNNReal) ω)
      simpa using this
    set X := ‖x z.toNNReal ω‖
    set Y := ‖x (delta τ z.toNNReal) ω‖
    set D := ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖
    have hX : 0 ≤ X := norm_nonneg _
    have hY : 0 ≤ Y := norm_nonneg _
    have hD : 0 ≤ D := norm_nonneg _
    simp only [hbdef]
    nlinarith [sq_nonneg (K₁ * X - K₃ * Y), sq_nonneg (X - D), mul_le_mul_of_nonneg_left hy hK3.le,
      mul_nonneg hK3.le hY, mul_nonneg hK1.le hX, sq_nonneg K₃, mul_self_le_mul_self hY hy]
  have h2τ : ENNReal.ofReal (2 * τ) = 2 * ENNReal.ofReal τ := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp
  calc ‖x s ω - x d ω‖ₑ ^ 2
      ≤ (‖∫ z in Set.Ioc (d : ℝ) s, drift S f u τ x z.toNNReal ω‖ₑ +
          ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ) ^ 2 := by
        rw [he]; gcongr; exact enorm_add_le _ _
    _ ≤ 2 * ‖∫ z in Set.Ioc (d : ℝ) s, drift S f u τ x z.toNNReal ω‖ₑ ^ 2 +
          2 * ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ ^ 2 := samp_sq_add _ _
    _ ≤ 2 * (ENNReal.ofReal τ * ∫⁻ z in Set.Ioc (d : ℝ) s,
          (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2
            + ENNReal.ofReal (4 * K₃ ^ 2) * ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ₑ ^ 2)) +
          2 * ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ ^ 2 := by
        gcongr
        calc ‖∫ z in Set.Ioc (d : ℝ) s, drift S f u τ x z.toNNReal ω‖ₑ ^ 2
            ≤ (∫⁻ z in Set.Ioc (d : ℝ) s, ENNReal.ofReal (b z)) ^ 2 := by gcongr
          _ ≤ volume (Set.Ioc (d : ℝ) s) * ∫⁻ z in Set.Ioc (d : ℝ) s, ENNReal.ofReal (b z) ^ 2 :=
              hcs
          _ ≤ _ := by gcongr with z; exact hpt z
    _ = _ := by rw [h2τ]; ring
theorem samp_step1 (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (hx : IsSol S f u g τ x₀ x J) (hτ : 0 < τ)
    {T : ℝ≥0} {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ) (hσT : ∀ ω, σ ω ≤ T) :
    ∀ᵐ ω ∂P, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω),
        ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * τ) * (ENNReal.ofReal τ *
        (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) *
            (∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ‖x v.toNNReal ω‖ₑ ^ 2)
         + ENNReal.ofReal (4 * K₃ ^ 2) * (∫⁻ v in Set.Ico (0 : ℝ) (σ ω),
              ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2)))
      + 2 * ∫⁻ v in Set.Ico (0 : ℝ) T, ‖martC S f u τ x₀ x (min v.toNNReal (σ ω)) ω -
          martC S f u τ x₀ x (min (delta τ v.toNNReal) (σ ω)) ω‖ₑ ^ 2 := by
  have hK2 : 0 < K₂ := h21.2.1
  have hK3 : 0 < K₃ := h22.1
  have hτr : (0 : ℝ) < τ := hτ
  have hxm := samp_prog_meas hx.prog
  have hσm := samp_stop_meas hσ
  have hMm := samp_martC_meas hx
  have hXm : Measurable (fun p : ℝ × Ω => ‖x p.1.toNNReal p.2‖ₑ ^ 2) :=
    (hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).enorm.pow_const 2
  have hDm : Measurable (fun p : ℝ × Ω =>
      ‖x p.1.toNNReal p.2 - x (delta τ p.1.toNNReal) p.2‖ₑ ^ 2) :=
    ((hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).sub
      (hxm.comp ((((samp_measurable_delta τ).comp measurable_real_toNNReal).comp
        measurable_fst).prodMk measurable_snd))).enorm.pow_const 2
  have hΦm := samp_meas_stopInt
    (G := fun v ω => ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2) hDm hσm
  have hΨm := samp_meas_stopInt (G := fun v ω => ‖x v.toNNReal ω‖ₑ ^ 2) hXm hσm
  set Mf : Ω → ℝ → ℝ≥0∞ := fun ω v => ‖martC S f u τ x₀ x (min v.toNNReal (σ ω)) ω -
      martC S f u τ x₀ x (min (delta τ v.toNNReal) (σ ω)) ω‖ₑ ^ 2 with hMfdef
  have hMfm : Measurable (fun p : Ω × ℝ => Mf p.1 p.2) := by
    have h1 : Measurable (fun p : Ω × ℝ => (min p.2.toNNReal (σ p.1), p.1)) :=
      ((measurable_real_toNNReal.comp measurable_snd).min (hσm.comp measurable_fst)).prodMk
        measurable_fst
    have h2 : Measurable (fun p : Ω × ℝ => (min (delta τ p.2.toNNReal) (σ p.1), p.1)) :=
      ((((samp_measurable_delta τ).comp measurable_real_toNNReal).comp measurable_snd).min
        (hσm.comp measurable_fst)).prodMk measurable_fst
    exact ((hMm.comp h1).sub (hMm.comp h2)).enorm.pow_const 2
  have hMωm : Measurable (fun ω => ∫⁻ v in Set.Ico (0 : ℝ) T, Mf ω v) :=
    hMfm.lintegral_prod_right'
  have hstep1 : ∀ᵐ ω ∂P, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω),
        ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * τ) * (ENNReal.ofReal τ *
        (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) *
            (∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ‖x v.toNNReal ω‖ₑ ^ 2)
         + ENNReal.ofReal (4 * K₃ ^ 2) * (∫⁻ v in Set.Ico (0 : ℝ) (σ ω),
              ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2)))
      + 2 * ∫⁻ v in Set.Ico (0 : ℝ) T, Mf ω v := by
    filter_upwards [goodSet_ae hx] with ω hω
    have hXω : Measurable (fun z : ℝ => ‖x z.toNNReal ω‖ₑ ^ 2) :=
      (hxm.comp (measurable_real_toNNReal.prodMk measurable_const)).enorm.pow_const 2
    have hDω : Measurable (fun z : ℝ => ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ₑ ^ 2) :=
      ((hxm.comp (measurable_real_toNNReal.prodMk measurable_const)).sub
        (hxm.comp (((samp_measurable_delta τ).comp measurable_real_toNNReal).prodMk
          measurable_const))).enorm.pow_const 2
    have hk : Measurable (fun z : ℝ => ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) *
          ‖x z.toNNReal ω‖ₑ ^ 2
        + ENNReal.ofReal (4 * K₃ ^ 2) * ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ₑ ^ 2) :=
      (hXω.const_mul _).add (hDω.const_mul _)
    have hMv : Measurable (fun v => Mf ω v) := Measurable.of_uncurry_left (f := Mf) hMfm
    calc ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2
        ≤ ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), (ENNReal.ofReal (2 * τ) *
            (∫⁻ z in Set.Ioc ((delta τ v.toNNReal : ℝ≥0) : ℝ) v.toNNReal,
              (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2
              + ENNReal.ofReal (4 * K₃ ^ 2) * ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ₑ ^ 2))
            + 2 * Mf ω v) := by
          refine setLIntegral_mono' measurableSet_Ico fun v hv => ?_
          have hv' : v.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hv.2.le
          simp only [hMfdef, min_eq_left hv', min_eq_left ((samp_delta_le _).trans hv')]
          exact samp_path h21 h22 hτ hω hxm v.toNNReal
      _ = ENNReal.ofReal (2 * τ) * (∫⁻ v in Set.Ico (0 : ℝ) (σ ω),
            ∫⁻ z in Set.Ioc ((delta τ v.toNNReal : ℝ≥0) : ℝ) v.toNNReal,
              (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2
              + ENNReal.ofReal (4 * K₃ ^ 2) * ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ₑ ^ 2))
            + 2 * ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), Mf ω v := by
          rw [lintegral_add_right _ (hMv.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ ENNReal.ofReal (2 * τ) * (ENNReal.ofReal τ * ∫⁻ z in Set.Ico (0 : ℝ) (σ ω),
              (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2
              + ENNReal.ofReal (4 * K₃ ^ 2) * ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ₑ ^ 2))
            + 2 * ∫⁻ v in Set.Ico (0 : ℝ) T, Mf ω v := by
          exact add_le_add (mul_le_mul' le_rfl (samp_swap hτ _ hk))
            (mul_le_mul' le_rfl (lintegral_mono_set
              (Set.Ico_subset_Ico_right (NNReal.coe_le_coe.2 (hσT ω)))))
      _ = _ := by
          rw [lintegral_add_left (hXω.const_mul _), lintegral_const_mul _ hXω,
            lintegral_const_mul _ hDω]
  exact hstep1
set_option maxHeartbeats 1000000 in
theorem samp_step3 (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (hx : IsSol S f u g τ x₀ x J) (hτ : 0 < τ)
    {T : ℝ≥0} {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ) :
    ∫⁻ ω, (∫⁻ v in Set.Ico (0 : ℝ) T, ‖martC S f u τ x₀ x (min v.toNNReal (σ ω)) ω -
          martC S f u τ x₀ x (min (delta τ v.toNNReal) (σ ω)) ω‖ₑ ^ 2) ∂P ≤
      ENNReal.ofReal τ * (ENNReal.ofReal (K₂ ^ 2) *
        ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ‖x v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) := by
  have hK2 : 0 < K₂ := h21.2.1
  have hK3 : 0 < K₃ := h22.1
  have hτr : (0 : ℝ) < τ := hτ
  have hxm := samp_prog_meas hx.prog
  have hσm := samp_stop_meas hσ
  have hMm := samp_martC_meas hx
  have hXm : Measurable (fun p : ℝ × Ω => ‖x p.1.toNNReal p.2‖ₑ ^ 2) :=
    (hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).enorm.pow_const 2
  have hDm : Measurable (fun p : ℝ × Ω =>
      ‖x p.1.toNNReal p.2 - x (delta τ p.1.toNNReal) p.2‖ₑ ^ 2) :=
    ((hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).sub
      (hxm.comp ((((samp_measurable_delta τ).comp measurable_real_toNNReal).comp
        measurable_fst).prodMk measurable_snd))).enorm.pow_const 2
  have hΦm := samp_meas_stopInt
    (G := fun v ω => ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2) hDm hσm
  have hΨm := samp_meas_stopInt (G := fun v ω => ‖x v.toNNReal ω‖ₑ ^ 2) hXm hσm
  set Mf : Ω → ℝ → ℝ≥0∞ := fun ω v => ‖martC S f u τ x₀ x (min v.toNNReal (σ ω)) ω -
      martC S f u τ x₀ x (min (delta τ v.toNNReal) (σ ω)) ω‖ₑ ^ 2 with hMfdef
  have hMfm : Measurable (fun p : Ω × ℝ => Mf p.1 p.2) := by
    have h1 : Measurable (fun p : Ω × ℝ => (min p.2.toNNReal (σ p.1), p.1)) :=
      ((measurable_real_toNNReal.comp measurable_snd).min (hσm.comp measurable_fst)).prodMk
        measurable_fst
    have h2 : Measurable (fun p : Ω × ℝ => (min (delta τ p.2.toNNReal) (σ p.1), p.1)) :=
      ((((samp_measurable_delta τ).comp measurable_real_toNNReal).comp measurable_snd).min
        (hσm.comp measurable_fst)).prodMk measurable_fst
    exact ((hMm.comp h1).sub (hMm.comp h2)).enorm.pow_const 2
  have hMωm : Measurable (fun ω => ∫⁻ v in Set.Ico (0 : ℝ) T, Mf ω v) :=
    hMfm.lintegral_prod_right'
  have hstep3 : ∫⁻ ω, (∫⁻ v in Set.Ico (0 : ℝ) T, Mf ω v) ∂P ≤
      ENNReal.ofReal τ * (ENNReal.ofReal (K₂ ^ 2) *
        ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ‖x v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) := by
    set Kf : Ω → ℝ → ℝ≥0∞ := fun ω z => (Set.Iic ((σ ω : ℝ))).indicator
      (fun z => ENNReal.ofReal (K₂ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2) z with hKfdef
    have hdm : Measurable (fun v : ℝ => ((delta τ v.toNNReal : ℝ≥0) : ℝ)) :=
      measurable_coe_nnreal_real.comp ((samp_measurable_delta τ).comp measurable_real_toNNReal)
    have htm : Measurable (fun v : ℝ => ((v.toNNReal : ℝ≥0) : ℝ)) :=
      measurable_coe_nnreal_real.comp measurable_real_toNNReal
    have hQm : Measurable (fun p : ℝ × Ω =>
        ∫⁻ z in Set.Ioc ((delta τ p.1.toNNReal : ℝ≥0) : ℝ) p.1.toNNReal, Kf p.2 z) := by
      have hE : MeasurableSet {q : (ℝ × Ω) × ℝ |
          (((delta τ q.1.1.toNNReal : ℝ≥0) : ℝ) < q.2 ∧ q.2 ≤ ((q.1.1.toNNReal : ℝ≥0) : ℝ)) ∧
            q.2 ≤ (σ q.1.2 : ℝ)} :=
        ((measurableSet_lt (hdm.comp (measurable_fst.comp measurable_fst)) measurable_snd).inter
          (measurableSet_le measurable_snd (htm.comp (measurable_fst.comp measurable_fst)))).inter
          (measurableSet_le measurable_snd
            (measurable_coe_nnreal_real.comp (hσm.comp (measurable_snd.comp measurable_fst))))
      have hH : Measurable (fun q : (ℝ × Ω) × ℝ =>
          ENNReal.ofReal (K₂ ^ 2) * ‖x q.2.toNNReal q.1.2‖ₑ ^ 2) :=
        ((hxm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))).enorm.pow_const 2).const_mul _
      have heq : (fun p : ℝ × Ω =>
          ∫⁻ z in Set.Ioc ((delta τ p.1.toNNReal : ℝ≥0) : ℝ) p.1.toNNReal, Kf p.2 z) =
          fun p => ∫⁻ z, Set.indicator {q : (ℝ × Ω) × ℝ |
            (((delta τ q.1.1.toNNReal : ℝ≥0) : ℝ) < q.2 ∧ q.2 ≤ ((q.1.1.toNNReal : ℝ≥0) : ℝ)) ∧
              q.2 ≤ (σ q.1.2 : ℝ)}
            (fun q => ENNReal.ofReal (K₂ ^ 2) * ‖x q.2.toNNReal q.1.2‖ₑ ^ 2) (p, z) := by
        funext p
        rw [← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun z => ?_
        simp only [hKfdef, Set.indicator, Set.mem_Ioc, Set.mem_Iic, Set.mem_setOf_eq]
        split_ifs <;> first | rfl | (exfalso; tauto)
      rw [heq]
      exact (hH.indicator hE).lintegral_prod_right'
    calc ∫⁻ ω, (∫⁻ v in Set.Ico (0 : ℝ) T, Mf ω v) ∂P
        = ∫⁻ v in Set.Ico (0 : ℝ) T, ∫⁻ ω, Mf ω v ∂P :=
          lintegral_lintegral_swap (f := fun ω v => Mf ω v) hMfm.aemeasurable
      _ ≤ ∫⁻ v in Set.Ico (0 : ℝ) T, ∫⁻ ω,
            (∫⁻ z in Set.Ioc ((delta τ v.toNNReal : ℝ≥0) : ℝ) v.toNNReal, Kf ω z) ∂P := by
          refine setLIntegral_mono' measurableSet_Ico fun v _ => ?_
          calc ∫⁻ ω, Mf ω v ∂P
              = ∫⁻ ω, ∫⁻ z in Set.Ioc ((delta τ v.toNNReal : ℝ≥0) : ℝ) ((v.toNNReal : ℝ≥0) : ℝ),
                  (if z ≤ σ ω then
                    ∑ k, ‖g (x z.toNNReal ω) (S.r z.toNNReal ω) z.toNNReal k‖ₑ ^ 2 else 0)
                  ∂volume ∂P :=
                martC_stopped_isometry hx hσ (samp_delta_le v.toNNReal)
            _ ≤ _ := by
                refine lintegral_mono fun ω => lintegral_mono fun z => ?_
                simp only [hKfdef, Set.indicator, Set.mem_Iic]
                split_ifs with h
                · rw [samp_sum_enorm_sq, ← samp_ofReal_mul_sq (by positivity)]
                  exact ENNReal.ofReal_le_ofReal (diff_bound h21 _ _)
                · exact le_rfl
      _ = ∫⁻ ω, (∫⁻ v in Set.Ico (0 : ℝ) T,
            (∫⁻ z in Set.Ioc ((delta τ v.toNNReal : ℝ≥0) : ℝ) v.toNNReal, Kf ω z)) ∂P :=
          (lintegral_lintegral_swap (μ := volume.restrict (Set.Ico (0 : ℝ) T)) (ν := P)
            (f := fun v ω =>
            ∫⁻ z in Set.Ioc ((delta τ v.toNNReal : ℝ≥0) : ℝ) v.toNNReal, Kf ω z)
            hQm.aemeasurable)
      _ ≤ ∫⁻ ω, ENNReal.ofReal τ * (ENNReal.ofReal (K₂ ^ 2) *
            ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ‖x v.toNNReal ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          have hXω : Measurable (fun z : ℝ => ‖x z.toNNReal ω‖ₑ ^ 2) :=
            (hxm.comp (measurable_real_toNNReal.prodMk measurable_const)).enorm.pow_const 2
          have hKm : Measurable (Kf ω) := (hXω.const_mul _).indicator measurableSet_Iic
          refine (samp_swap hτ T hKm).trans (mul_le_mul' le_rfl ?_)
          calc ∫⁻ z in Set.Ico (0 : ℝ) T, Kf ω z
              = ∫⁻ z in Set.Iic (σ ω : ℝ) ∩ Set.Ico (0 : ℝ) T,
                  ENNReal.ofReal (K₂ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2 := by
                simp only [hKfdef]
                rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
            _ ≤ ∫⁻ z in Set.Icc (0 : ℝ) (σ ω), ENNReal.ofReal (K₂ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2 :=
                lintegral_mono_set fun z hz => ⟨hz.2.1, hz.1⟩
            _ = ∫⁻ z in Set.Ico (0 : ℝ) (σ ω), ENNReal.ofReal (K₂ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2 :=
                setLIntegral_congr Ico_ae_eq_Icc.symm
            _ = _ := lintegral_const_mul _ hXω
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact hstep3
set_option maxHeartbeats 1000000 in
theorem stopped_sampling (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (hx : IsSol S f u g τ x₀ x J) (hτ : 0 < τ) (hτK : (τ : ℝ) ≤ 1 / (4 * K₃))
    {T R : ℝ≥0} {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ) (hσT : ∀ ω, σ ω ≤ T)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ σ ω, ‖x t ω‖ ≤ R) :
    ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω),
        ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂volume ∂P ≤
      ENNReal.ofReal (2 * τ * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2)
          / (1 - 8 * τ ^ 2 * K₃ ^ 2))
        * ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ‖x v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
  have hK2 : 0 < K₂ := h21.2.1
  have hK3 : 0 < K₃ := h22.1
  have hτr : (0 : ℝ) < τ := hτ
  have hxm := samp_prog_meas hx.prog
  have hσm := samp_stop_meas hσ
  have hMm := samp_martC_meas hx
  have hXm : Measurable (fun p : ℝ × Ω => ‖x p.1.toNNReal p.2‖ₑ ^ 2) :=
    (hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).enorm.pow_const 2
  have hDm : Measurable (fun p : ℝ × Ω =>
      ‖x p.1.toNNReal p.2 - x (delta τ p.1.toNNReal) p.2‖ₑ ^ 2) :=
    ((hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).sub
      (hxm.comp ((((samp_measurable_delta τ).comp measurable_real_toNNReal).comp
        measurable_fst).prodMk measurable_snd))).enorm.pow_const 2
  have hΦm := samp_meas_stopInt
    (G := fun v ω => ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2) hDm hσm
  have hΨm := samp_meas_stopInt (G := fun v ω => ‖x v.toNNReal ω‖ₑ ^ 2) hXm hσm
  have hstep1 := samp_step1 h21 h22 hx hτ hσ hσT
  have hstep3 := samp_step3 (T := T) h21 h22 hx hτ hσ
  set Mf : Ω → ℝ → ℝ≥0∞ := fun ω v => ‖martC S f u τ x₀ x (min v.toNNReal (σ ω)) ω -
      martC S f u τ x₀ x (min (delta τ v.toNNReal) (σ ω)) ω‖ₑ ^ 2 with hMfdef
  have hMfm : Measurable (fun p : Ω × ℝ => Mf p.1 p.2) := by
    have h1 : Measurable (fun p : Ω × ℝ => (min p.2.toNNReal (σ p.1), p.1)) :=
      ((measurable_real_toNNReal.comp measurable_snd).min (hσm.comp measurable_fst)).prodMk
        measurable_fst
    have h2 : Measurable (fun p : Ω × ℝ => (min (delta τ p.2.toNNReal) (σ p.1), p.1)) :=
      ((((samp_measurable_delta τ).comp measurable_real_toNNReal).comp measurable_snd).min
        (hσm.comp measurable_fst)).prodMk measurable_fst
    exact ((hMm.comp h1).sub (hMm.comp h2)).enorm.pow_const 2
  have hMωm : Measurable (fun ω => ∫⁻ v in Set.Ico (0 : ℝ) T, Mf ω v) :=
    hMfm.lintegral_prod_right'
  have hstep2 : ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω),
        ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂volume ∂P ≤
      ENNReal.ofReal (2 * τ) * (ENNReal.ofReal τ *
        (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) *
            (∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ‖x v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P)
         + ENNReal.ofReal (4 * K₃ ^ 2) * (∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω),
              ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂volume ∂P)))
      + 2 * ∫⁻ ω, (∫⁻ v in Set.Ico (0 : ℝ) T, Mf ω v) ∂P := by
    refine (lintegral_mono_ae hstep1).trans (le_of_eq ?_)
    rw [lintegral_add_right _ (hMωm.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hΨm.const_mul _),
      lintegral_const_mul _ hΨm, lintegral_const_mul _ hΦm, lintegral_const_mul _ hMωm]
  have hfin : ∀ (G : ℝ → Ω → ℝ≥0∞) (c : ℝ), (∀ᵐ ω ∂P, ∀ v ∈ Set.Ico (0 : ℝ) (σ ω),
      G v ω ≤ ENNReal.ofReal c) →
      ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), G v ω ∂volume ∂P < ⊤ := by
    intro G c hG
    have h1 : ∀ᵐ ω ∂P, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), G v ω ≤
        ENNReal.ofReal c * ENNReal.ofReal T := by
      filter_upwards [hG] with ω hω
      calc ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), G v ω ≤ ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ENNReal.ofReal c :=
            setLIntegral_mono' measurableSet_Ico hω
        _ = ENNReal.ofReal c * volume (Set.Ico (0 : ℝ) (σ ω)) := setLIntegral_const _ _
        _ ≤ _ := by
            rw [Real.volume_Ico, sub_zero]
            exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 (hσT ω)))
    refine (lintegral_mono_ae h1).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hIfin := hfin (fun v ω => ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2)
    ((2 * R) ^ 2) (by
      filter_upwards [hR] with ω hω v hv
      have hv' : v.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hv.2.le
      have h1 := hω _ hv'
      have h2 := hω _ ((samp_delta_le (τ := τ) _).trans hv')
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have := norm_sub_le (x v.toNNReal ω) (x (delta τ v.toNNReal) ω)
      have h0 : 0 ≤ ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ := norm_nonneg _
      nlinarith)
  have hJfin := hfin (fun v ω => ‖x v.toNNReal ω‖ₑ ^ 2) ((R : ℝ) ^ 2) (by
      filter_upwards [hR] with ω hω v hv
      have hv' : v.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hv.2.le
      have h1 := hω _ hv'
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h0 : 0 ≤ ‖x v.toNNReal ω‖ := norm_nonneg _
      nlinarith)
  have hβ : 8 * (τ : ℝ) ^ 2 * K₃ ^ 2 ≤ 1 / 2 := by
    have h1 : (τ : ℝ) * K₃ ≤ 1 / 4 := by
      have := hτK
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h0 : 0 ≤ (τ : ℝ) * K₃ := by positivity
    nlinarith
  refine samp_absorb (by positivity) (by positivity) (by linarith) hIfin hJfin ?_
  refine hstep2.trans ?_
  set I := ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω),
    ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂volume ∂P
  set Jn := ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ‖x v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
  have e1 : ENNReal.ofReal (2 * τ) * ENNReal.ofReal τ = ENNReal.ofReal (2 * τ * τ) :=
    (ENNReal.ofReal_mul (by positivity)).symm
  have e2 : ENNReal.ofReal (2 * τ * τ) * ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) =
      ENNReal.ofReal (2 * τ * τ * (2 * K₁ ^ 2 + 4 * K₃ ^ 2)) :=
    (ENNReal.ofReal_mul (by positivity)).symm
  have e3 : ENNReal.ofReal (2 * τ * τ) * ENNReal.ofReal (4 * K₃ ^ 2) =
      ENNReal.ofReal (2 * τ * τ * (4 * K₃ ^ 2)) :=
    (ENNReal.ofReal_mul (by positivity)).symm
  have e4 : 2 * (ENNReal.ofReal τ * ENNReal.ofReal (K₂ ^ 2)) =
      ENNReal.ofReal (2 * (τ * K₂ ^ 2)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ τ)]
    simp
  have e5 : ENNReal.ofReal (2 * τ * τ * (2 * K₁ ^ 2 + 4 * K₃ ^ 2)) +
      ENNReal.ofReal (2 * (τ * K₂ ^ 2)) =
      ENNReal.ofReal (2 * τ * τ * (2 * K₁ ^ 2 + 4 * K₃ ^ 2) + 2 * (τ * K₂ ^ 2)) :=
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  calc ENNReal.ofReal (2 * τ) * (ENNReal.ofReal τ *
        (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) * Jn + ENNReal.ofReal (4 * K₃ ^ 2) * I))
      + 2 * ∫⁻ ω, (∫⁻ v in Set.Ico (0 : ℝ) T, Mf ω v) ∂P
      ≤ ENNReal.ofReal (2 * τ) * (ENNReal.ofReal τ *
        (ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2) * Jn + ENNReal.ofReal (4 * K₃ ^ 2) * I))
      + 2 * (ENNReal.ofReal τ * (ENNReal.ofReal (K₂ ^ 2) * Jn)) :=
        add_le_add le_rfl (mul_le_mul' le_rfl hstep3)
    _ = (ENNReal.ofReal (2 * τ) * ENNReal.ofReal τ * ENNReal.ofReal (2 * K₁ ^ 2 + 4 * K₃ ^ 2)
          + 2 * (ENNReal.ofReal τ * ENNReal.ofReal (K₂ ^ 2))) * Jn
        + ENNReal.ofReal (2 * τ) * ENNReal.ofReal τ * ENNReal.ofReal (4 * K₃ ^ 2) * I := by ring
    _ = _ := by
        rw [e1, e2, e3, e4, e5]
        congr 3 <;> ring
theorem samp_hitT_mono {R R' : ℝ≥0} (h : R ≤ R') (T : ℝ≥0) (ω : Ω) :
    hitT x R T ω ≤ hitT x R' T ω := by
  unfold hitT
  apply csInf_le_csInf (OrderBot.bddBelow _) ⟨T, Or.inr rfl⟩
  intro t ht
  rcases ht with ht | ht
  · left
    simp only [Set.mem_setOf_eq] at ht ⊢
    exact le_trans (by exact_mod_cast h) ht
  · right; exact ht
theorem samp_fixedT (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (hx : IsSol S f u g τ x₀ x J) (hτ : 0 < τ) (hτK : (τ : ℝ) ≤ 1 / (4 * K₃)) (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) T,
        ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂volume ∂P ≤
      ENNReal.ofReal (2 * τ * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2)
          / (1 - 8 * τ ^ 2 * K₃ ^ 2))
        * ∫⁻ ω, ∫⁻ v in Set.Ici (0 : ℝ), ‖x v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
  have hxm := samp_prog_meas hx.prog
  have hXm : Measurable (fun p : ℝ × Ω => ‖x p.1.toNNReal p.2‖ₑ ^ 2) :=
    (hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).enorm.pow_const 2
  have hDm : Measurable (fun p : ℝ × Ω =>
      ‖x p.1.toNNReal p.2 - x (delta τ p.1.toNNReal) p.2‖ₑ ^ 2) :=
    ((hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).sub
      (hxm.comp ((((samp_measurable_delta τ).comp measurable_real_toNNReal).comp
        measurable_fst).prodMk measurable_snd))).enorm.pow_const 2
  set Rn : ℕ → ℝ≥0 := fun k => ‖x₀‖₊ + 1 + k with hRn
  have hRlt : ∀ k, ‖x₀‖ < (Rn k : ℝ) := fun k => by
    simp only [hRn]; push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hRmono : Monotone Rn := fun a b hab => by
    simp only [hRn]; gcongr
  set F : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ v in Set.Ico (0 : ℝ) (hitT x (Rn k) T ω),
    ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 with hFdef
  have hFm : ∀ k, Measurable (F k) := fun k =>
    samp_meas_stopInt (G := fun v ω => ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2) hDm
      (samp_stop_meas (hitT_isStop hx (Rn k) T))
  have hFmono : Monotone F := fun a b hab ω =>
    lintegral_mono_set (Set.Ico_subset_Ico_right
      (NNReal.coe_le_coe.2 (samp_hitT_mono (hRmono hab) T ω)))
  have hFk : ∀ k, ∫⁻ ω, F k ω ∂P ≤ ENNReal.ofReal (2 * τ * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2)
          / (1 - 8 * τ ^ 2 * K₃ ^ 2))
        * ∫⁻ ω, ∫⁻ v in Set.Ici (0 : ℝ), ‖x v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
    intro k
    refine (stopped_sampling h21 h22 hx hτ hτK (hitT_isStop hx (Rn k) T) (hitT_le (Rn k) T)
      (hitT_bound hx (hRlt k) T)).trans (mul_le_mul' le_rfl (lintegral_mono fun ω => ?_))
    exact lintegral_mono_set Set.Ico_subset_Ici_self
  have hpt : ∀ᵐ ω ∂P, ∫⁻ v in Set.Ico (0 : ℝ) T,
      ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ≤ ⨆ k, F k ω := by
    filter_upwards [hitT_eventually hx T] with ω ⟨R₀, hR₀⟩
    obtain ⟨k, hk⟩ := exists_nat_ge (R₀ : ℝ)
    have hle : R₀ ≤ Rn k := by
      rw [← NNReal.coe_le_coe]; simp only [hRn]; push_cast
      have h0 := norm_nonneg x₀
      linarith
    refine le_trans (le_of_eq ?_) (le_iSup (fun k => F k ω) k)
    simp only [hFdef, hR₀ (Rn k) hle]
  calc ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) T,
        ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ⨆ k, F k ω ∂P := lintegral_mono_ae hpt
    _ = ⨆ k, ∫⁻ ω, F k ω ∂P := lintegral_iSup hFm hFmono
    _ ≤ _ := iSup_le hFk
theorem unstopped_sampling (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (hx : IsSol S f u g τ x₀ x J) (hτ : 0 < τ) (hτK : (τ : ℝ) ≤ 1 / (4 * K₃)) :
    ∫⁻ ω, ∫⁻ v in Set.Ici (0 : ℝ),
        ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂volume ∂P ≤
      ENNReal.ofReal (2 * τ * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2)
          / (1 - 8 * τ ^ 2 * K₃ ^ 2))
        * ∫⁻ ω, ∫⁻ v in Set.Ici (0 : ℝ), ‖x v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
  have hxm := samp_prog_meas hx.prog
  have hDm : Measurable (fun p : ℝ × Ω =>
      ‖x p.1.toNNReal p.2 - x (delta τ p.1.toNNReal) p.2‖ₑ ^ 2) :=
    ((hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).sub
      (hxm.comp ((((samp_measurable_delta τ).comp measurable_real_toNNReal).comp
        measurable_fst).prodMk measurable_snd))).enorm.pow_const 2
  set F : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ v in Set.Ico (0 : ℝ) ((k : ℝ≥0) : ℝ),
    ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 with hFdef
  have hFm : ∀ k, Measurable (F k) := fun k =>
    samp_meas_stopInt (G := fun v ω => ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2) hDm
      (σ := fun _ => (k : ℝ≥0)) measurable_const
  have hsets : Monotone (fun k : ℕ => Set.Ico (0 : ℝ) ((k : ℝ≥0) : ℝ)) := fun a b hab =>
    Set.Ico_subset_Ico_right (by exact_mod_cast hab)
  have hFmono : Monotone F := fun a b hab ω => lintegral_mono_set (hsets hab)
  have hU : Set.Ici (0 : ℝ) = ⋃ k : ℕ, Set.Ico (0 : ℝ) ((k : ℝ≥0) : ℝ) := by
    ext v
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico, NNReal.coe_natCast]
    constructor
    · intro hv
      obtain ⟨k, hk⟩ := exists_nat_gt v
      exact ⟨k, hv, hk⟩
    · rintro ⟨k, hv, -⟩; exact hv
  have hpt : ∀ ω, ∫⁻ v in Set.Ici (0 : ℝ),
      ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 = ⨆ k, F k ω := by
    intro ω
    rw [hU, setLIntegral_iUnion_of_directed _ hsets.directed_le]
  calc ∫⁻ ω, ∫⁻ v in Set.Ici (0 : ℝ),
        ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ ω, ⨆ k, F k ω ∂P := lintegral_congr hpt
    _ = ⨆ k, ∫⁻ ω, F k ω ∂P := lintegral_iSup hFm hFmono
    _ ≤ _ := iSup_le fun k => samp_fixedT h21 h22 hx hτ hτK (k : ℝ≥0)
end Samp
end You2015.Asymp.Lib


