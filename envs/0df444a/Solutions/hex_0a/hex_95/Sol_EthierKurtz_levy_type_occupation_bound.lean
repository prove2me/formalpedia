-- Prove2me | solution 1 for EthierKurtz.levy_type_occupation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:01:32.99906+00:00
-- url     : https://prove2.me/submissions/2cd67a66-ea0d-4150-84b4-d73e0d341e51

import Theorems.hex_32.hex_5d.Thm_EthierKurtz_levy_type_local_krylov

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

namespace LevyEKM

lemma coercive {d : ℕ} [NeZero d] (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ u, u ≠ 0 → 0 < inner ℝ u (a₀ u)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u) := by
  set S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 with hSdef
  have hS : IsCompact S := isCompact_sphere _ _
  have hne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin d) => inner ℝ u (a₀ u) :=
    continuous_id.inner a₀.continuous
  obtain ⟨u₀, hu₀, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hu₀0 : u₀ ≠ 0 := by
    intro h; rw [h] at hu₀; simp [S] at hu₀
  refine ⟨_, hpos u₀ hu₀0, fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  set v := ‖u‖⁻¹ • u with hv
  have hvS : v ∈ S := by simp [S, v, norm_smul, hn.ne']
  have h1 : inner ℝ u₀ (a₀ u₀) ≤ inner ℝ v (a₀ v) := hmin hvS
  have e : inner ℝ u (a₀ u) = ‖u‖ ^ 2 * inner ℝ v (a₀ v) := by
    simp only [v, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma small_ball {d : ℕ} (ν₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) ν₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∫ y in Metric.closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂ν₀ < η := by
  set s : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n => Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / ((n : ℝ) + 1)) with hs
  have hanti : Antitone s := by
    intro m n hmn
    apply Metric.closedBall_subset_closedBall
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  have ht := tendsto_setIntegral_of_antitone (μ := ν₀)
    (f := fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))
    (fun n => Metric.isClosed_closedBall.measurableSet) hanti ⟨0, hint.integrableOn⟩
  have hzero : ∫ y in ⋂ n, s n, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂ν₀ = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have : y = 0 := by
      by_contra hne
      have hpos : 0 < ‖y‖ := norm_pos_iff.2 hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have h := Set.mem_iInter.1 hy n
      rw [hs, Metric.mem_closedBall, dist_zero_right] at h
      linarith
    simp [this]
  rw [hzero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

theorem main (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (M : ℝ) (ha : Continuous a) (hA : ∀ z, ‖a z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ p : ℝ, 1 < p ∧ ∀ (T R ε : ℝ), 0 < ε → ∃ N : ℝ, 0 ≤ N ∧
      ∀ b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Measurable b → (∀ z, ‖b z‖ ≤ M) →
        ∀ (Ω : Type) (m : MeasurableSpace Ω),
          letI : MeasurableSpace Ω := m
          ∀ P : Measure Ω, IsProbabilityMeasure P →
            ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
              EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X →
              ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
                ∫⁻ w, (∫⁻ u in Set.Icc (0 : ℝ) T,
                    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
                      (fun x => ENNReal.ofReal (g (u, x))) (X u.toNNReal w)) ∂P ≤
                  ENNReal.ofReal N *
                    (∫⁻ z in Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
                      ENNReal.ofReal (g z) ^ p) ^ (1 / p) + ENNReal.ofReal ε := by
  obtain ⟨Mν, hMν⟩ := (hsetwise Set.univ MeasurableSet.univ).2
  set M' := max M Mν with hM'
  have hmeasν : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) :=
    fun Γ hΓ => (hsetwise Γ hΓ).1.measurable
  have hmass : ∀ z, ∫ y, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) ≤ M' := fun z => by
    have := hMν z
    rw [setIntegral_univ] at this
    exact (le_abs_self _).trans (this.trans (le_max_right _ _))
  have hcell : ∀ z₀ : ℝ × EuclideanSpace ℝ (Fin d), 0 ≤ z₀.1 → ∃ δ r N : ℝ, 0 < δ ∧ 0 < r ∧
      0 ≤ N ∧ ∀ b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Measurable b → (∀ z, ‖b z‖ ≤ M) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X →
          ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
            ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) *
              (Set.Icc (z₀.1 - δ) (z₀.1 + δ) ×ˢ Metric.closedBall z₀.2 r).indicator g
                (t, X t.toNNReal w))) ∂P ≤
              ENNReal.ofReal N * eLpNorm ((Set.Icc (z₀.1 - δ) (z₀.1 + δ) ×ˢ
                Metric.closedBall z₀.2 r).indicator g) (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
    intro z₀ h0
    set a₀ := a (z₀.1.toNNReal, z₀.2) with ha₀
    obtain ⟨c, hc, hell⟩ := coercive a₀ (hpos _)
    obtain ⟨ε₀, hε₀, hK⟩ := EthierKurtz.levy_type_local_krylov d a₀ c hc (hsym _) hell
    obtain ⟨ρ, hρ, hρm⟩ := small_ball (ν (z₀.1.toNNReal, z₀.2)) (hfinite _) hε₀
    set O : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := {z | ‖a z - a₀‖ < ε₀} ∩
      {z | ∫ y in Metric.closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) < ε₀} with hO
    have hOo : IsOpen O := (isOpen_lt (ha.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (hsetwise _ Metric.isClosed_closedBall.measurableSet).1 continuous_const)
    have hz : (z₀.1.toNNReal, z₀.2) ∈ O := ⟨by simpa [a₀] using hε₀, hρm⟩
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hOo _ hz
    obtain ⟨N, hN0, hN⟩ := hK M' (η / 8) (η / 4) ρ z₀.1 z₀.2 (by positivity) (by positivity) hρ h0
    refine ⟨η / 4, η / 8, N, by positivity, by positivity, hN0, ?_⟩
    intro b hb hbM Ω _ P _ X hX g hg hg01
    refine hN a b ν ha.measurable hb (fun z => ⟨(hA z).trans (le_max_left _ _),
      (hbM z).trans (le_max_left _ _)⟩) hfinite hmeasν hmass ?_ μ Ω P X hX g hg hg01
    intro t x ht hx
    have hmem : (t, x) ∈ O := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, NNReal.dist_eq, Real.coe_toNNReal _ h0]
      apply max_lt
      · show |(t : ℝ) - z₀.1| < η
        linarith
      · show dist x z₀.2 < η
        linarith)
    exact ⟨hmem.1.le, hmem.2.le⟩
  refine ⟨(d : ℝ) + 3, by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith, fun T R ε hε => ?_⟩
  set K := Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R with hKdef
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKm : MeasurableSet K := measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hcell' := fun z (hz : z ∈ K) => hcell z hz.1.1
  choose! δ r N hδ hr hN0 hN using hcell'
  set U : ℝ × EuclideanSpace ℝ (Fin d) → Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun z => Set.Icc (z.1 - δ z) (z.1 + δ z) ×ˢ Metric.closedBall z.2 (r z) with hUdef
  have hU : ∀ z ∈ K, U z ∈ 𝓝 z := fun z hz =>
    prod_mem_nhds (Icc_mem_nhds (by linarith [hδ z hz]) (by linarith [hδ z hz]))
      (Metric.closedBall_mem_nhds _ (hr z hz))
  have hUm : ∀ z, MeasurableSet (U z) := fun z =>
    measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover U hU
  refine ⟨Real.exp T * ∑ z ∈ t, N z,
    mul_nonneg (Real.exp_pos T).le (Finset.sum_nonneg fun z hz => hN0 z (htK z hz)), ?_⟩
  intro b hb hbM Ω m P hP X hX g hg hg01
  set g' := K.indicator g with hg'def
  have hg' : Measurable g' := hg.indicator hKm
  have hg'01 : ∀ z, 0 ≤ g' z ∧ g' z ≤ 1 := fun z => by
    classical
    rw [hg'def, Set.indicator_apply]
    split_ifs
    · exact hg01 z
    · exact ⟨le_rfl, zero_le_one⟩
  set c := ENNReal.ofReal (Real.exp T) with hc
  set F : ℝ × EuclideanSpace ℝ (Fin d) → Ω → ℝ → ℝ≥0∞ := fun z w u =>
    ENNReal.ofReal (Real.exp (-u) * (U z).indicator g' (u, X u.toNNReal w)) with hF
  have hXm : Measurable (fun q : Ω × ℝ => X q.2.toNNReal q.1) :=
    hX.1.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)
  have hFm : ∀ z, Measurable (fun q : Ω × ℝ => F z q.1 q.2) := fun z =>
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp measurable_snd.neg).mul
      (((hg'.indicator (hUm z))).comp (measurable_snd.prodMk hXm)))
  -- pointwise domination
  have hpt : ∀ w, ∀ u ∈ Set.Icc (0 : ℝ) T,
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun x => ENNReal.ofReal (g (u, x))) (X u.toNNReal w) ≤ ∑ z ∈ t, c * F z w u := by
    intro w u hu
    by_cases hx : X u.toNNReal w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · rw [Set.indicator_of_mem hx]
      have hK : (u, X u.toNNReal w) ∈ K := ⟨hu, hx⟩
      obtain ⟨z, hzt, hzU⟩ : ∃ z ∈ t, (u, X u.toNNReal w) ∈ U z := by
        have := hcov hK
        simpa [Set.mem_iUnion] using this
      refine le_trans ?_ (Finset.single_le_sum (f := fun z => c * F z w u)
        (fun _ _ => zero_le) hzt)
      simp only [hc, hF]
      rw [Set.indicator_of_mem hzU, hg'def, Set.indicator_of_mem hK,
        ← ENNReal.ofReal_mul (Real.exp_pos T).le]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ Real.exp T * Real.exp (-u) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hu.2])
      have hg0 := (hg01 (u, X u.toNNReal w)).1
      nlinarith
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hIcc : Set.Icc (0 : ℝ) T ≤ᵐ[volume] Set.Ioi (0 : ℝ) :=
    (Set.Icc_subset_Ici_self.eventuallyLE).trans Ioi_ae_eq_Ici.symm.le
  have hLp : eLpNorm g' (ENNReal.ofReal ((d : ℝ) + 3)) volume =
      (∫⁻ z in K, ENNReal.ofReal (g z) ^ ((d : ℝ) + 3)) ^ (1 / ((d : ℝ) + 3)) := by
    have hp0 : (0 : ℝ) < (d : ℝ) + 3 := by positivity
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← lintegral_indicator hKm]
    congr 2
    funext x
    classical
    rw [hg'def]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.enorm_of_nonneg (hg01 x).1]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp [ENNReal.zero_rpow_of_pos hp0]
  calc ∫⁻ w, (∫⁻ u in Set.Icc (0 : ℝ) T,
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun x => ENNReal.ofReal (g (u, x))) (X u.toNNReal w)) ∂P
      ≤ ∫⁻ w, (∫⁻ u in Set.Ioi (0 : ℝ), ∑ z ∈ t, c * F z w u) ∂P := by
        apply lintegral_mono fun w => ?_
        exact (setLIntegral_mono' measurableSet_Icc (hpt w)).trans (lintegral_mono_set' hIcc)
    _ = ∑ z ∈ t, c * ∫⁻ w, (∫⁻ u in Set.Ioi (0 : ℝ), F z w u) ∂P := by
        have e1 : ∀ w, ∫⁻ u in Set.Ioi (0 : ℝ), ∑ z ∈ t, c * F z w u =
            ∑ z ∈ t, c * ∫⁻ u in Set.Ioi (0 : ℝ), F z w u := fun w => by
          rw [lintegral_finsetSum]
          · exact Finset.sum_congr rfl fun z _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          · exact fun z _ => ((hFm z).comp measurable_prodMk_left).const_mul _
        simp_rw [e1]
        rw [lintegral_finsetSum]
        · exact Finset.sum_congr rfl fun z _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        · exact fun z _ => ((hFm z).lintegral_prod_right').const_mul _
    _ ≤ ∑ z ∈ t, c * (ENNReal.ofReal (N z) * eLpNorm g' (ENNReal.ofReal ((d : ℝ) + 3)) volume) := by
        apply Finset.sum_le_sum fun z hz => ?_
        gcongr
        have := hP
        exact (hN z (htK z hz) b hb hbM Ω P X hX g' hg' hg'01).trans
          (mul_le_mul_of_nonneg_left (eLpNorm_indicator_le _) zero_le)
    _ = ENNReal.ofReal (Real.exp T * ∑ z ∈ t, N z) *
          eLpNorm g' (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
        rw [ENNReal.ofReal_mul (Real.exp_pos T).le,
          ENNReal.ofReal_sum_of_nonneg fun z hz => hN0 z (htK z hz), Finset.mul_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ _ := by rw [hLp]; exact le_self_add

end LevyEKM

open EthierKurtz in
theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (M : ℝ) (ha : Continuous a) (hA : ∀ z, ‖a z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ p : ℝ, 1 < p ∧ ∀ (T R ε : ℝ), 0 < ε → ∃ N : ℝ, 0 ≤ N ∧
      ∀ b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Measurable b → (∀ z, ‖b z‖ ≤ M) →
        ∀ (Ω : Type) (m : MeasurableSpace Ω),
          letI : MeasurableSpace Ω := m
          ∀ P : Measure Ω, IsProbabilityMeasure P →
            ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
              SolvesLevyTypeMartingaleProblem a b ν μ P X →
              ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
                ∫⁻ w, (∫⁻ u in Set.Icc (0 : ℝ) T,
                    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
                      (fun x => ENNReal.ofReal (g (u, x))) (X u.toNNReal w)) ∂P ≤
                  ENNReal.ofReal N *
                    (∫⁻ z in Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
                      ENNReal.ofReal (g z) ^ p) ^ (1 / p) + ENNReal.ofReal ε := 
  LevyEKM.main d a ν M ha hA hsym hpos hfinite hsetwise μ
