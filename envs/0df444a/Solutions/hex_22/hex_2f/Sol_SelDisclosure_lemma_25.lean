-- Prove2me | solution 1 for SelDisclosure.lemma_25
-- status  : ACCEPTED   (disprove)
-- author  : @amenyxia
-- created : 2026-12-18T07:18:58.542612+00:00
-- url     : https://prove2.me/submissions/98fc92c6-851f-4266-b9ae-fa6dc904c6ee

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq

open MeasureTheory ProbabilityTheory Filter Topology
open SelDisclosure

section Counterexample25

private noncomputable def gfun (x : ℝ) : ℝ := max 0 (6 * x * (1 - x))

private lemma gfun_nonneg (x : ℝ) : 0 ≤ gfun x := le_max_left _ _

private lemma gfun_support (x : ℝ) (hx : x ∉ Set.Icc (0 : ℝ) 1) : gfun x = 0 := by
  unfold gfun
  apply max_eq_left
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h <;> nlinarith

private lemma gfun_of_mem (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : gfun x = 6 * x * (1 - x) := by
  unfold gfun
  apply max_eq_right
  nlinarith [hx.1, hx.2]

private lemma gfun_eq_indicator : gfun = Set.indicator (Set.Icc 0 1) (fun x => 6 * x * (1 - x)) := by
  funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, gfun_of_mem x hx]
  · rw [Set.indicator_of_notMem hx, gfun_support x hx]

private lemma gfun_cont : Continuous gfun := continuous_const.max (by fun_prop)

private lemma gfun_integrable : Integrable gfun := by
  rw [gfun_eq_indicator]
  exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

private lemma gfun_total : ∫ x, gfun x = 1 := by
  rw [gfun_eq_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hfn : (fun x : ℝ => 6 * x * (1 - x)) = fun x => 6 * x - 6 * x ^ 2 := by funext x; ring
  rw [hfn, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · simp [integral_pow]; norm_num
  · exact (by fun_prop : Continuous fun x : ℝ => 6 * x).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ => 6 * x ^ 2).intervalIntegrable _ _

private noncomputable def pfun (x : ℝ) : ℝ := 6 * x * (1 - x)

private lemma pfun_contDiff : ContDiff ℝ ⊤ pfun := by unfold pfun; fun_prop

private lemma leftDerivIter_gfun (n : ℕ) :
    ∀ y ∈ Set.Ioc (0 : ℝ) 1, leftDerivIter gfun n y = iteratedDeriv n pfun y := by
  induction n with
  | zero =>
    intro y hy
    simp only [leftDerivIter, iteratedDeriv_zero]
    exact gfun_of_mem y (Set.Ioc_subset_Icc_self hy)
  | succ n ih =>
    intro y hy
    simp only [leftDerivIter]
    have hev : leftDerivIter gfun n =ᶠ[nhdsWithin y (Set.Iic y)] iteratedDeriv n pfun := by
      have : Set.Ioc 0 y ∈ nhdsWithin y (Set.Iic y) := Ioc_mem_nhdsLE hy.1
      filter_upwards [this] with z hz
      exact ih z ⟨hz.1, hz.2.trans hy.2⟩
    rw [hev.derivWithin_eq (ih y hy)]
    have hd : DifferentiableAt ℝ (iteratedDeriv n pfun) y :=
      (pfun_contDiff.differentiable_iteratedDeriv n (by simp)) y
    rw [hd.derivWithin (uniqueDiffWithinAt_Iic y), iteratedDeriv_succ]

private lemma gfun_mainText : ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (leftDerivIter gfun n) (Set.Iic x) x := by
  intro n x hx
  have hev : leftDerivIter gfun n =ᶠ[nhdsWithin x (Set.Iic x)] iteratedDeriv n pfun := by
    have : Set.Ioc 0 x ∈ nhdsWithin x (Set.Iic x) := Ioc_mem_nhdsLE hx.1
    filter_upwards [this] with z hz
    exact leftDerivIter_gfun n z ⟨hz.1, hz.2.trans hx.2⟩
  have hd : DifferentiableAt ℝ (iteratedDeriv n pfun) x :=
    (pfun_contDiff.differentiable_iteratedDeriv n (by simp)) x
  exact hd.differentiableWithinAt.congr_of_eventuallyEq hev (leftDerivIter_gfun n x hx)

private noncomputable def G1 : Game 2 Unit where
  θ := ![0, 1]
  θ_mono := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  prior := ![1 / 2, 1 / 2]
  prior_nonneg := by intro j; fin_cases j <;> norm_num
  prior_sum := by simp [Fin.sum_univ_two]; norm_num
  f := fun _ _ => 1
  f_nonneg := by intro _ _; norm_num
  f_sum := by intro _; simp
  g := fun _ => gfun
  g_nonneg := fun _ x => gfun_nonneg x
  g_support := fun _ x hx => gfun_support x hx
  g_integrable := fun _ => gfun_integrable
  g_total := fun _ => gfun_total

private lemma G1_mainText : MainTextData G1 :=
  ⟨gfun, fun _ => rfl, gfun_cont.continuousOn, by simp [gfun], gfun_mainText⟩

private def mkM (x : ℝ) : Unit → ℝ := fun _ => x

private lemma eq_mkM (m : Unit → ℝ) : m = mkM (m ()) := by
  funext ⟨⟩; rfl

private lemma dataset_G1_eq (t : ℝ × Fin 2) : dataset G1 t = mkM t.1 := by
  funext ⟨⟩; simp [dataset, G1, mkM]

private lemma canSend_mkM_iff (μ : ℝ) (m : Unit → ℝ) :
    CanSend (mkM μ) m ↔ 0 ≤ m () ∧ m () ≤ μ := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0 (), h1 ()⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun ⟨⟩ => h0, fun ⟨⟩ => h1⟩

private lemma completeDatasets_G1 :
    completeDatasets G1 = {m : Unit → ℝ | m () ∈ Set.Icc (0 : ℝ) 1} := by
  ext m
  constructor
  · rintro ⟨μ, hμ, _, rfl⟩
    rw [dataset_G1_eq]
    exact hμ
  · intro hm
    exact ⟨m (), hm, 0, by rw [dataset_G1_eq, ← eq_mkM]⟩

private lemma postMean_G1 (β : (Unit → ℝ) → Fin 2 → ℝ) (m : Unit → ℝ) :
    postMean G1 β m = β m 1 := by
  simp [postMean, G1, Fin.sum_univ_two]

private lemma postMean_G1_mem (β : (Unit → ℝ) → Fin 2 → ℝ) (hbel : ∀ m, IsBeliefVec (β m))
    (m : Unit → ℝ) : postMean G1 β m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [postMean_G1]
  refine ⟨(hbel m).1 1, ?_⟩
  have hsum : β m 0 + β m 1 = 1 := by simpa [Fin.sum_univ_two] using (hbel m).2
  linarith [(hbel m).1 0]

private lemma typeLaw_G1_isFinite : IsFiniteMeasure (typeLaw G1) := by
  constructor
  unfold typeLaw
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin 2,
      (Measure.map (fun μ : ℝ => (μ, j)) (volume.withDensity fun μ => ENNReal.ofReal (G1.g j μ)))
        Set.univ = 1 := by
    intro j
    have hm : Measurable (fun μ : ℝ => (μ, j)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (G1.g_integrable j) (ae_of_all _ (G1.g_nonneg j)),
      G1.g_total j, ENNReal.ofReal_one]
  simp only [hterm, mul_one]
  exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top

private lemma typeLaw_G1_slice (j : Fin 2) {s : Set ℝ} (hs : MeasurableSet s) :
    typeLaw G1 {t : ℝ × Fin 2 | t.2 = j ∧ t.1 ∈ s} =
      ENNReal.ofReal (1 / 2) * ∫⁻ μ in s, ENNReal.ofReal (gfun μ) := by
  unfold typeLaw
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hmeas_set : MeasurableSet {t : ℝ × Fin 2 | t.2 = j ∧ t.1 ∈ s} :=
    (measurableSet_eq.preimage measurable_snd).inter (hs.preimage measurable_fst)
  have hm : ∀ i : Fin 2, Measurable (fun μ : ℝ => (μ, i)) := fun i => measurable_id.prodMk measurable_const
  have hslice : ∀ i : Fin 2,
      (Measure.map (fun μ : ℝ => (μ, i)) (volume.withDensity fun μ => ENNReal.ofReal (G1.g i μ)))
        {t : ℝ × Fin 2 | t.2 = j ∧ t.1 ∈ s} =
      if i = j then ∫⁻ μ in s, ENNReal.ofReal (gfun μ) else 0 := by
    intro i
    rw [Measure.map_apply (hm i) hmeas_set]
    by_cases hij : i = j
    · subst hij
      have hpre : (fun μ : ℝ => (μ, i)) ⁻¹' {t : ℝ × Fin 2 | t.2 = i ∧ t.1 ∈ s} = s := by
        ext μ; simp
      rw [if_pos rfl, hpre, withDensity_apply _ hs]
      rfl
    · have hpre : (fun μ : ℝ => (μ, i)) ⁻¹' {t : ℝ × Fin 2 | t.2 = j ∧ t.1 ∈ s} = ∅ := by
        ext μ; simp [hij]
      rw [if_neg hij, hpre, measure_empty]
  simp only [hslice]
  rcases j with ⟨_ | _ | n, hj⟩
  · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
    rw [hj0, Fin.sum_univ_two]
    simp [G1]
  · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
    rw [hj1, Fin.sum_univ_two]
    simp [G1]
  · omega

private lemma typeLaw_G1_ae_Icc :
    ∀ᵐ t ∂(typeLaw G1), t.1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have hset : {t : ℝ × Fin 2 | t.1 ∉ Set.Icc (0 : ℝ) 1} =
      {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ (Set.Icc (0 : ℝ) 1)ᶜ} ∪
      {t : ℝ × Fin 2 | t.2 = 1 ∧ t.1 ∈ (Set.Icc (0 : ℝ) 1)ᶜ} := by
    ext ⟨μ, j⟩
    rcases j with ⟨_ | _ | n, hj⟩
    · simp [show (⟨0, hj⟩ : Fin 2) = 0 from rfl]
    · simp [show (⟨1, hj⟩ : Fin 2) = 1 from rfl]
    · omega
  rw [hset]
  have h0 : ∫⁻ μ in (Set.Icc (0 : ℝ) 1)ᶜ, ENNReal.ofReal (gfun μ) = 0 := by
    have hcongr : Set.EqOn (fun μ => ENNReal.ofReal (gfun μ)) (fun _ => 0) (Set.Icc (0 : ℝ) 1)ᶜ := by
      intro μ hμ; dsimp only; rw [gfun_support μ hμ, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun (MeasurableSet.compl measurableSet_Icc) hcongr]
    simp
  have hm0 := typeLaw_G1_slice 0 (s := (Set.Icc (0 : ℝ) 1)ᶜ) (MeasurableSet.compl measurableSet_Icc)
  have hm1 := typeLaw_G1_slice 1 (s := (Set.Icc (0 : ℝ) 1)ᶜ) (MeasurableSet.compl measurableSet_Icc)
  rw [h0, mul_zero] at hm0 hm1
  exact measure_union_null hm0 hm1

private lemma gfun_lintegral_Ioc_pos {a : ℝ} (ha : a < 1) :
    0 < ∫⁻ μ in Set.Ioc a 1, ENNReal.ofReal (gfun μ) := by
  let c : ℝ := max a 0
  have hc0 : 0 ≤ c := le_max_right _ _
  have hc1 : c < 1 := max_lt ha zero_lt_one
  let d : ℝ := (c + 1) / 2
  have hcd : c < d := by dsimp only [d]; linarith
  have hd1 : d < 1 := by dsimp only [d]; linarith
  have hsub : Set.Icc d ((d + 1) / 2) ⊆ Set.Ioc a 1 := by
    intro x hx
    refine ⟨lt_of_le_of_lt (le_max_left a 0) (lt_of_lt_of_le hcd hx.1),
      hx.2.trans (by linarith)⟩
  let δ : ℝ := min (6 * d * (1 - (d + 1) / 2)) 1
  have hδ : 0 < δ := lt_min (by nlinarith) zero_lt_one
  have hlow : ∀ x ∈ Set.Icc d ((d + 1) / 2), ENNReal.ofReal δ ≤ ENNReal.ofReal (gfun x) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [gfun_of_mem x hxIcc]
    refine le_trans (min_le_left _ _) ?_
    nlinarith [hx.1, hx.2]
  calc 0 < ENNReal.ofReal δ * volume (Set.Icc d ((d + 1) / 2)) := by
        rw [Real.volume_Icc]
        refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' ?_
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        linarith
    _ = ∫⁻ _ in Set.Icc d ((d + 1) / 2), ENNReal.ofReal δ := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ μ in Set.Icc d ((d + 1) / 2), ENNReal.ofReal (gfun μ) :=
        setLIntegral_mono_ae (ENNReal.continuous_ofReal.comp gfun_cont).aemeasurable
          (ae_of_all _ fun x hx => hlow x hx)
    _ ≤ ∫⁻ μ in Set.Ioc a 1, ENNReal.ofReal (gfun μ) :=
        lintegral_mono_set hsub

private lemma jointLaw_G1_slice (σ : Kernel (ℝ × Fin 2) (Unit → ℝ)) [IsMarkovKernel σ]
    (j : Fin 2) {A : Set (Unit → ℝ)} (hA : MeasurableSet A) :
    jointLaw G1 σ {p | p.1.2 = j ∧ p.2 ∈ A} =
      ∫⁻ t in {t : ℝ × Fin 2 | t.2 = j}, σ t A ∂(typeLaw G1) := by
  have := typeLaw_G1_isFinite
  have hmeas : MeasurableSet {p : (ℝ × Fin 2) × (Unit → ℝ) | p.1.2 = j ∧ p.2 ∈ A} :=
    ((measurableSet_eq.preimage measurable_snd).preimage measurable_fst).inter
      (hA.preimage measurable_snd)
  rw [jointLaw, Measure.compProd_apply hmeas]
  have hcongr : (fun t : ℝ × Fin 2 => σ t (Prod.mk t ⁻¹' {p | p.1.2 = j ∧ p.2 ∈ A})) =
      Set.indicator {t : ℝ × Fin 2 | t.2 = j} (fun t => σ t A) := by
    ext t
    rw [Set.indicator_apply]
    by_cases ht : t.2 = j
    · simp only [Set.mem_ofPred_eq, ht, ↓reduceIte]
      congr 1; ext m; simp [ht]
    · simp only [Set.mem_ofPred_eq, ht, ↓reduceIte]
      have hpre : Prod.mk t ⁻¹' {p : (ℝ × Fin 2) × (Unit → ℝ) | p.1.2 = j ∧ p.2 ∈ A} = ∅ := by
        ext m; simp [ht]
      rw [hpre, measure_empty]
  rw [hcongr]
  have hsj : MeasurableSet {t : ℝ × Fin 2 | t.2 = j} := measurableSet_eq.preimage measurable_snd
  rw [lintegral_indicator hsj]

private lemma no_imitEq_G1 : ¬ ∃ (σ : Kernel (ℝ × Fin 2) (Unit → ℝ)) (β : (Unit → ℝ) → Fin 2 → ℝ),
    IsImitationEq G1 σ β := by
  rintro ⟨σ, β, ⟨hmk, hbel, ⟨hmeas, hbc⟩, hopt⟩, himit⟩
  have := typeLaw_G1_isFinite
  have := hmk
  let u : ℝ → ℝ := fun μ => outcomeAt G1 β (mkM μ)
  have hu_mem : ∀ μ, 0 ≤ μ → u μ ∈ Set.Icc (0 : ℝ) 1 := by
    intro μ hμ
    refine ⟨?_, ?_⟩
    · exact (postMean_G1_mem β hbel 0).1.trans
        (le_csSup ⟨1, by rintro _ ⟨m, _, rfl⟩; exact (postMean_G1_mem β hbel m).2⟩
          ⟨0, ⟨le_rfl, fun ⟨⟩ => hμ⟩, rfl⟩)
    · refine csSup_le ⟨_, 0, ⟨le_rfl, fun ⟨⟩ => hμ⟩, rfl⟩ ?_
      rintro _ ⟨m, _, rfl⟩; exact (postMean_G1_mem β hbel m).2
  have hu_mono : MonotoneOn u (Set.Ici 0) := by
    intro μ₁ hμ₁ μ₂ _ h12
    refine csSup_le_csSup ⟨1, by rintro _ ⟨m, _, rfl⟩; exact (postMean_G1_mem β hbel m).2⟩
      ⟨_, 0, ⟨le_rfl, fun ⟨⟩ => hμ₁⟩, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    change CanSend (mkM μ₁) m at hm
    rw [canSend_mkM_iff] at hm
    exact ⟨m, (canSend_mkM_iff μ₂ m).mpr ⟨hm.1, hm.2.trans h12⟩, rfl⟩
  have hu0 : u 0 = 0 := by
    apply le_antisymm _ (hu_mem 0 le_rfl).1
    have h0 := (himit (0, 0) (by norm_num)).2.1
    rw [dataset_G1_eq] at h0
    have hnull : σ (0, 0) {mkM 0}ᶜ = 0 := by
      refine measure_mono_null (fun m hm => ?_) (hopt (0, 0) (by norm_num))
      intro ⟨hsend, _⟩
      rw [dataset_G1_eq, canSend_mkM_iff] at hsend
      apply hm
      rw [Set.mem_singleton_iff, eq_mkM m]
      congr 1
      linarith [hsend.1, hsend.2]
    have hnot : ¬ G1.θ 0 < u 0 := fun hlt => h0 hlt hnull
    simpa [G1, u] using hnot
  have hσ1 : ∀ μ ∈ Set.Icc (0 : ℝ) 1, σ (μ, 1) = Measure.dirac (mkM μ) := by
    intro μ hμ
    have hn : ¬ G1.θ 1 < outcomeAt G1 β (dataset G1 (μ, 1)) := by
      rw [dataset_G1_eq]
      have hle : u μ ≤ 1 := (hu_mem μ hμ.1).2
      simpa [G1, u] using hle
    have heq := (himit (μ, 1) hμ).2.2 hn
    rwa [dataset_G1_eq] at heq
  have hopt_pm : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ m ∂(σ (μ, 0)), postMean G1 β m = u μ := by
    intro μ hμ
    have h0 := hopt (μ, 0) hμ
    rw [← ae_iff] at h0
    filter_upwards [h0] with m hm
    apply le_antisymm
    · refine le_csSup ⟨1, by rintro _ ⟨m', _, rfl⟩; exact (postMean_G1_mem β hbel m').2⟩
        ⟨m, by simpa [dataset_G1_eq] using hm.1, rfl⟩
    · refine csSup_le ⟨_, 0, ⟨le_rfl, fun ⟨⟩ => hμ.1⟩, rfl⟩ ?_
      rintro _ ⟨m', hm', rfl⟩
      exact hm.2 m' (by simpa [dataset_G1_eq] using hm')
  -- Prove 0 < u 1
  have hu1_pos : 0 < u 1 := by
    by_contra hle
    push Not at hle
    have hzero : u 1 = 0 := le_antisymm hle (hu_mem 1 zero_le_one).1
    have hcompl_null : msgLaw G1 σ (completeDatasets G1)ᶜ = 0 := by
      have hcd_meas : MeasurableSet (completeDatasets G1) := by
        rw [completeDatasets_G1]
        exact measurableSet_Icc.preimage (measurable_pi_apply ())
      rw [msgLaw, Measure.map_apply measurable_snd hcd_meas.compl, jointLaw,
        Measure.compProd_apply (hcd_meas.compl.preimage measurable_snd)]
      have hae : ∀ᵐ t ∂(typeLaw G1), σ t (Prod.mk t ⁻¹' (Prod.snd ⁻¹' (completeDatasets G1)ᶜ)) = 0 := by
        filter_upwards [typeLaw_G1_ae_Icc] with t ht
        exact (himit t ht).1
      rw [lintegral_congr_ae hae, lintegral_zero]
    have hbc1 := hbc 1 Set.univ MeasurableSet.univ
    have hjl1 : jointLaw G1 σ {p | p.1.2 = 1 ∧ p.2 ∈ Set.univ} = ENNReal.ofReal (1 / 2) := by
      rw [jointLaw_G1_slice σ 1 MeasurableSet.univ]
      have hs1 : MeasurableSet {t : ℝ × Fin 2 | t.2 = 1} := measurableSet_eq.preimage measurable_snd
      have hcongr : Set.EqOn (fun t : ℝ × Fin 2 => σ t Set.univ) (fun _ => 1) {t | t.2 = 1} := by
        intro t _; simp
      rw [setLIntegral_congr_fun hs1 hcongr, setLIntegral_one]
      have hts := typeLaw_G1_slice 1 MeasurableSet.univ
      have htot : ∫⁻ μ in Set.univ, ENNReal.ofReal (gfun μ) = 1 := by
        rw [setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal gfun_integrable
          (ae_of_all _ gfun_nonneg), gfun_total, ENNReal.ofReal_one]
      have hseq : {t : ℝ × Fin 2 | t.2 = 1} = {t | t.2 = 1 ∧ t.1 ∈ Set.univ} := by
        ext t; simp
      rw [hseq, hts, htot, mul_one]
    have hmr : ∫⁻ m in Set.univ, ENNReal.ofReal (β m 1) ∂(msgLaw G1 σ) = 0 := by
      rw [setLIntegral_univ]
      have hae : ∀ᵐ m ∂(msgLaw G1 σ), ENNReal.ofReal (β m 1) = 0 := by
        have hcd_ae : ∀ᵐ m ∂(msgLaw G1 σ), m ∈ completeDatasets G1 := ae_iff.mpr hcompl_null
        filter_upwards [hcd_ae] with m hcd
        rw [completeDatasets_G1] at hcd
        have hmle : β m 1 ≤ u 1 := by
          rw [← postMean_G1 β m]
          refine le_csSup ⟨1, by rintro _ ⟨m', _, rfl⟩; exact (postMean_G1_mem β hbel m').2⟩
            ⟨m, (canSend_mkM_iff 1 m).mpr hcd, rfl⟩
        rw [hzero] at hmle
        exact ENNReal.ofReal_eq_zero.mpr hmle
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [hjl1, hmr] at hbc1
    simp at hbc1
  -- Key step: any μ ∈ [0, 1] with 0 < u μ has μ' < μ with u μ' = u μ
  have himit_witness : ∀ μ ∈ Set.Icc (0 : ℝ) 1, 0 < u μ → ∃ μ' ∈ Set.Ico 0 μ, u μ' = u μ := by
    intro μ hμ hpos
    have hlt : G1.θ 0 < outcomeAt G1 β (dataset G1 (μ, 0)) := by
      rw [dataset_G1_eq]; exact hpos
    have hne := (himit (μ, 0) hμ).2.1 hlt
    rw [dataset_G1_eq] at hne
    have hnull1 : σ (μ, 0) (completeDatasets G1)ᶜ = 0 := (himit (μ, 0) hμ).1
    have hnull2 : σ (μ, 0) {m | ¬ (CanSend (mkM μ) m ∧
        ∀ m', CanSend (mkM μ) m' → postMean G1 β m' ≤ postMean G1 β m)} = 0 := by
      simpa [dataset_G1_eq] using hopt (μ, 0) hμ
    have hnonempty : ({mkM μ}ᶜ ∩ completeDatasets G1 ∩
        {m | CanSend (mkM μ) m ∧ ∀ m', CanSend (mkM μ) m' → postMean G1 β m' ≤ postMean G1 β m}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : {mkM μ}ᶜ ⊆ (completeDatasets G1)ᶜ ∪
          {m | ¬ (CanSend (mkM μ) m ∧ ∀ m', CanSend (mkM μ) m' → postMean G1 β m' ≤ postMean G1 β m)} := by
        intro m hm
        by_contra hnot
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
        have : m ∈ {mkM μ}ᶜ ∩ completeDatasets G1 ∩
            {m | CanSend (mkM μ) m ∧ ∀ m', CanSend (mkM μ) m' → postMean G1 β m' ≤ postMean G1 β m} :=
          ⟨⟨hm, hnot.1⟩, hnot.2⟩
        rw [hempty] at this
        exact this
      exact hne (measure_mono_null hsub (measure_union_null hnull1 hnull2))
    obtain ⟨m, ⟨hm_ne, hm_cd⟩, hm_send, hm_opt⟩ := hnonempty
    rw [canSend_mkM_iff] at hm_send
    have hm_lt : m () < μ := by
      refine lt_of_le_of_ne hm_send.2 fun heq => hm_ne ?_
      rw [Set.mem_singleton_iff, eq_mkM m, heq]
    have hpm_eq : postMean G1 β m = u μ := by
      apply le_antisymm
      · refine le_csSup ⟨1, by rintro _ ⟨m', _, rfl⟩; exact (postMean_G1_mem β hbel m').2⟩
          ⟨m, (canSend_mkM_iff μ m).mpr hm_send, rfl⟩
      · refine csSup_le ⟨_, 0, ⟨le_rfl, fun ⟨⟩ => hμ.1⟩, rfl⟩ ?_
        rintro _ ⟨m', hm', rfl⟩
        exact hm_opt m' hm'
    refine ⟨m (), ⟨hm_send.1, hm_lt⟩, le_antisymm (hu_mono hm_send.1 hμ.1 hm_send.2) ?_⟩
    rw [← hpm_eq]
    refine le_csSup ⟨1, by rintro _ ⟨m', _, rfl⟩; exact (postMean_G1_mem β hbel m').2⟩
      ⟨m, (canSend_mkM_iff (m ()) m).mpr ⟨hm_send.1, le_rfl⟩, rfl⟩
  -- Define μ₁ = sInf {μ ∈ [0, 1] | u μ = u 1}
  let S : Set ℝ := {μ ∈ Set.Icc (0 : ℝ) 1 | u μ = u 1}
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  let μ₁ : ℝ := sInf S
  have hμ₁_nonneg : 0 ≤ μ₁ := le_csInf hS_ne fun x hx => hx.1.1
  have hμ₁_lt_one : μ₁ < 1 := by
    obtain ⟨μ', hμ'0, hμ'eq⟩ := himit_witness 1 ⟨zero_le_one, le_rfl⟩ hu1_pos
    exact lt_of_le_of_lt (csInf_le hS_bdd ⟨⟨hμ'0.1, hμ'0.2.le⟩, hμ'eq⟩) hμ'0.2
  have hu_on_Ioc : ∀ μ ∈ Set.Ioc μ₁ 1, u μ = u 1 := by
    intro μ hμ
    obtain ⟨x, hxS, hxlt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hμ.1
    exact le_antisymm (hu_mono (hμ₁_nonneg.trans hμ.1.le) (Set.mem_Ici.mpr zero_le_one) hμ.2)
      (hxS.2 ▸ hu_mono hxS.1.1 (hμ₁_nonneg.trans hμ.1.le) hxlt.le)
  have hu_μ₁_lt : u μ₁ < u 1 := by
    refine lt_of_le_of_ne (hu_mono hμ₁_nonneg (Set.mem_Ici.mpr zero_le_one) hμ₁_lt_one.le) ?_
    intro heq
    have hμ₁_pos : 0 < μ₁ := by
      by_contra hle
      have h0 : μ₁ = 0 := le_antisymm (not_lt.mp hle) hμ₁_nonneg
      rw [h0, hu0] at heq
      linarith [hu1_pos]
    obtain ⟨μ', hμ'0, hμ'eq⟩ := himit_witness μ₁ ⟨hμ₁_nonneg, hμ₁_lt_one.le⟩ (heq ▸ hu1_pos)
    have hle : μ₁ ≤ μ' := csInf_le hS_bdd ⟨⟨hμ'0.1, hμ'0.2.le.trans hμ₁_lt_one.le⟩, heq ▸ hμ'eq⟩
    linarith [hμ'0.2]
  -- Define A = {m | m () ∈ Ioc μ₁ 1}
  let A : Set (Unit → ℝ) := {m | m () ∈ Set.Ioc μ₁ 1}
  have hA_meas : MeasurableSet A := measurableSet_Ioc.preimage (measurable_pi_apply ())
  have hσ0_Ioc : ∀ μ ∈ Set.Ioc μ₁ 1, σ (μ, 0) A = 1 := by
    intro μ hμ
    have hμ_Icc : μ ∈ Set.Icc (0 : ℝ) 1 := ⟨hμ₁_nonneg.trans hμ.1.le, hμ.2⟩
    have hAc_null : σ (μ, 0) Aᶜ = 0 := by
      have hnull1 := (himit (μ, 0) hμ_Icc).1
      have hnull2 : σ (μ, 0) {m | ¬ (CanSend (mkM μ) m ∧
          ∀ m', CanSend (mkM μ) m' → postMean G1 β m' ≤ postMean G1 β m)} = 0 := by
        simpa [dataset_G1_eq] using hopt (μ, 0) hμ_Icc
      refine measure_mono_null (fun m hm => ?_) (measure_union_null hnull1 hnull2)
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
      have hsend := (canSend_mkM_iff μ m).mp hnot.2.1
      have hpm : postMean G1 β m = u μ := by
        apply le_antisymm
        · refine le_csSup ⟨1, by rintro _ ⟨m', _, rfl⟩; exact (postMean_G1_mem β hbel m').2⟩
            ⟨m, hnot.2.1, rfl⟩
        · refine csSup_le ⟨_, 0, ⟨le_rfl, fun ⟨⟩ => hμ_Icc.1⟩, rfl⟩ ?_
          rintro _ ⟨m', hm', rfl⟩; exact hnot.2.2 m' hm'
      apply hm
      refine ⟨?_, hsend.2.trans hμ.2⟩
      by_contra hle
      push Not at hle
      have hle_u : postMean G1 β m ≤ u μ₁ :=
        le_csSup ⟨1, by rintro _ ⟨m', _, rfl⟩; exact (postMean_G1_mem β hbel m').2⟩
          ⟨m, (canSend_mkM_iff μ₁ m).mpr ⟨hsend.1, hle⟩, rfl⟩
      rw [hpm, hu_on_Ioc μ hμ] at hle_u
      linarith [hu_μ₁_lt]
    have hsum := measure_add_measure_compl (μ := σ (μ, 0)) hA_meas
    rw [hAc_null, add_zero, measure_univ] at hsum
    exact hsum
  have hσ0_Icc : ∀ μ ∈ Set.Icc 0 μ₁, σ (μ, 0) A = 0 := by
    intro μ hμ
    have hμ_Icc : μ ∈ Set.Icc (0 : ℝ) 1 := ⟨hμ.1, hμ.2.trans hμ₁_lt_one.le⟩
    have hnull : σ (μ, 0) {m | ¬ (CanSend (mkM μ) m ∧
        ∀ m', CanSend (mkM μ) m' → postMean G1 β m' ≤ postMean G1 β m)} = 0 := by
      simpa [dataset_G1_eq] using hopt (μ, 0) hμ_Icc
    refine measure_mono_null (fun m hm => ?_) hnull
    intro ⟨hsend, _⟩
    rw [canSend_mkM_iff] at hsend
    linarith [hm.1, hsend.2, hμ.2]
  -- Rule out u 1 = 1
  have hu1_lt_one : u 1 < 1 := by
    refine lt_of_le_of_ne (hu_mem 1 zero_le_one).2 ?_
    intro hu1_eq
    let B0 : Set (Unit → ℝ) := {m | β m 0 = 0}
    have hB0_meas : MeasurableSet B0 := measurableSet_eq.preimage (hmeas 0)
    have hbc0 := hbc 0 B0 hB0_meas
    have hmr : ∫⁻ m in B0, ENNReal.ofReal (β m 0) ∂(msgLaw G1 σ) = 0 := by
      have hcongr : Set.EqOn (fun m => ENNReal.ofReal (β m 0)) (fun _ => 0) B0 := by
        intro m hm; dsimp only [B0] at hm ⊢; rw [hm, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun hB0_meas hcongr]
      simp
    have hσ0_B0 : ∀ μ ∈ Set.Ioc μ₁ 1, σ (μ, 0) B0 = 1 := by
      intro μ hμ
      have hμ_Icc : μ ∈ Set.Icc (0 : ℝ) 1 := ⟨hμ₁_nonneg.trans hμ.1.le, hμ.2⟩
      have hBc_null : σ (μ, 0) B0ᶜ = 0 := by
        change (σ (μ, 0)) {m | ¬ m ∈ B0} = 0
        rw [← ae_iff]
        filter_upwards [hopt_pm μ hμ_Icc] with m hpm
        rw [hu_on_Ioc μ hμ, hu1_eq, postMean_G1] at hpm
        have hsum : β m 0 + β m 1 = 1 := by simpa [Fin.sum_univ_two] using (hbel m).2
        change β m 0 = 0
        linarith
      have hsum := measure_add_measure_compl (μ := σ (μ, 0)) hB0_meas
      rw [hBc_null, add_zero, measure_univ] at hsum
      exact hsum
    have hpos_jl : 0 < jointLaw G1 σ {p | p.1.2 = 0 ∧ p.2 ∈ B0} := by
      rw [jointLaw_G1_slice σ 0 hB0_meas]
      have hsub : {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} ⊆ {t : ℝ × Fin 2 | t.2 = 0} :=
        fun t ht => ht.1
      have hmeas_sub : MeasurableSet {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} :=
        (measurableSet_eq.preimage measurable_snd).inter (measurableSet_Ioc.preimage measurable_fst)
      have hcongr : Set.EqOn (fun t : ℝ × Fin 2 => σ t B0) (fun _ => 1)
          {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} := by
        intro ⟨μ, j⟩ ⟨hj, hμ⟩; dsimp only at hj hμ ⊢; rw [hj]; exact hσ0_B0 μ hμ
      calc 0 < typeLaw G1 {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} := by
            rw [typeLaw_G1_slice 0 measurableSet_Ioc]
            exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
              (gfun_lintegral_Ioc_pos hμ₁_lt_one).ne'
        _ = ∫⁻ _ in {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1}, 1 ∂(typeLaw G1) := by
            rw [setLIntegral_one]
        _ = ∫⁻ t in {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1}, σ t B0 ∂(typeLaw G1) := by
            rw [setLIntegral_congr_fun hmeas_sub hcongr]
        _ ≤ ∫⁻ t in {t : ℝ × Fin 2 | t.2 = 0}, σ t B0 ∂(typeLaw G1) :=
            lintegral_mono_set hsub
    rw [hmr] at hbc0
    rw [hbc0] at hpos_jl
    exact lt_irrefl 0 hpos_jl
  -- Show β m 1 = u 1 msgLaw-a.e. on A
  let B : Set (Unit → ℝ) := A ∩ {m | β m 1 < u 1}
  have hB_meas : MeasurableSet B :=
    hA_meas.inter (measurableSet_lt (hmeas 1) measurable_const)
  have hB_null : msgLaw G1 σ B = 0 := by
    have hjl0 : jointLaw G1 σ {p | p.1.2 = 0 ∧ p.2 ∈ B} = 0 := by
      rw [jointLaw_G1_slice σ 0 hB_meas]
      have hae : ∀ᵐ t ∂((typeLaw G1).restrict {t : ℝ × Fin 2 | t.2 = 0}), σ t B = 0 := by
        have hae_Icc : ∀ᵐ t ∂((typeLaw G1).restrict {t : ℝ × Fin 2 | t.2 = 0}), t.1 ∈ Set.Icc (0 : ℝ) 1 :=
          ae_restrict_of_ae typeLaw_G1_ae_Icc
        have hae_eq : ∀ᵐ t ∂((typeLaw G1).restrict {t : ℝ × Fin 2 | t.2 = 0}), t.2 = 0 :=
          ae_restrict_mem (measurableSet_eq.preimage measurable_snd)
        filter_upwards [hae_Icc, hae_eq] with t ht_Icc ht2
        rcases t with ⟨μ, j⟩
        dsimp only at ht2 ht_Icc ⊢
        subst ht2
        by_cases hμ : μ ≤ μ₁
        · exact measure_mono_null Set.inter_subset_left (hσ0_Icc μ ⟨ht_Icc.1, hμ⟩)
        · push Not at hμ
          have hae_pm := hopt_pm μ ht_Icc
          refine measure_mono_null (s := B) (t := {m | postMean G1 β m ≠ u μ})
            (fun m hm hpm => by
              rw [postMean_G1, hu_on_Ioc μ ⟨hμ, ht_Icc.2⟩] at hpm
              have hlt : β m 1 < u 1 := hm.2
              linarith)
            (ae_iff.mp hae_pm)
      rw [lintegral_congr_ae hae, lintegral_zero]
    have hbc0 := hbc 0 B hB_meas
    rw [hjl0] at hbc0
    have hle_int : ENNReal.ofReal (1 - u 1) * msgLaw G1 σ B ≤ 0 := by
      calc ENNReal.ofReal (1 - u 1) * msgLaw G1 σ B
          = ∫⁻ _ in B, ENNReal.ofReal (1 - u 1) ∂(msgLaw G1 σ) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ m in B, ENNReal.ofReal (β m 0) ∂(msgLaw G1 σ) := by
            refine setLIntegral_mono_ae' hB_meas (ae_of_all _ fun m hm => ?_)
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum : β m 0 + β m 1 = 1 := by simpa [Fin.sum_univ_two] using (hbel m).2
            have hlt : β m 1 < u 1 := hm.2
            linarith
        _ = 0 := hbc0.symm
    have hpos_coef : ENNReal.ofReal (1 - u 1) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu1_lt_one)).ne'
    exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle_int)).resolve_left hpos_coef
  -- Finiteness of msgLaw G1 σ
  have hmsg_fin : IsFiniteMeasure (msgLaw G1 σ) := by
    constructor
    rw [msgLaw, Measure.map_apply measurable_snd MeasurableSet.univ, jointLaw,
      Measure.compProd_apply (MeasurableSet.univ.preimage measurable_snd)]
    have hcongr : (fun t : ℝ × Fin 2 => σ t (Prod.mk t ⁻¹' (Prod.snd ⁻¹' Set.univ))) = fun _ => 1 := by
      ext t; simp
    rw [hcongr, lintegral_one]
    exact measure_lt_top (typeLaw G1) Set.univ
  -- Helper: on any measurable E ⊆ A, β m 1 = u 1 and β m 0 = 1 - u 1 msgLaw-a.e.,
  -- hence jointLaw(j, E) = ofReal(...) * msgLaw E
  have hjl_sub_A : ∀ {E : Set (Unit → ℝ)}, MeasurableSet E → E ⊆ A →
      jointLaw G1 σ {p | p.1.2 = 1 ∧ p.2 ∈ E} = ENNReal.ofReal (u 1) * msgLaw G1 σ E ∧
      jointLaw G1 σ {p | p.1.2 = 0 ∧ p.2 ∈ E} = ENNReal.ofReal (1 - u 1) * msgLaw G1 σ E := by
    intro E hE_meas hEA
    have hm1 : ∀ m ∈ E \ B, β m 1 = u 1 := by
      intro m ⟨hmE, hmB⟩
      have hmA := hEA hmE
      have hmle : β m 1 ≤ u 1 := by
        rw [← postMean_G1 β m]
        refine le_csSup ⟨1, by rintro _ ⟨m', _, rfl⟩; exact (postMean_G1_mem β hbel m').2⟩
          ⟨m, (canSend_mkM_iff 1 m).mpr ⟨hμ₁_nonneg.trans hmA.1.le, hmA.2⟩, rfl⟩
      have hmnlt : ¬ β m 1 < u 1 := fun hlt => hmB ⟨hmA, hlt⟩
      linarith
    have hae_notB : ∀ᵐ m ∂((msgLaw G1 σ).restrict E), m ∉ B :=
      ae_restrict_of_ae (ae_iff.mpr (by simpa using hB_null))
    have hae_E : ∀ᵐ m ∂((msgLaw G1 σ).restrict E), m ∈ E := ae_restrict_mem hE_meas
    have hae1 : ∀ᵐ m ∂((msgLaw G1 σ).restrict E), ENNReal.ofReal (β m 1) = ENNReal.ofReal (u 1) := by
      filter_upwards [hae_E, hae_notB] with m hmE hmB
      rw [hm1 m ⟨hmE, hmB⟩]
    have heq1 : ∫⁻ m in E, ENNReal.ofReal (β m 1) ∂(msgLaw G1 σ) = ENNReal.ofReal (u 1) * msgLaw G1 σ E := by
      rw [lintegral_congr_ae hae1, setLIntegral_const]
    have hae0 : ∀ᵐ m ∂((msgLaw G1 σ).restrict E), ENNReal.ofReal (β m 0) = ENNReal.ofReal (1 - u 1) := by
      filter_upwards [hae_E, hae_notB] with m hmE hmB
      have hsum : β m 0 + β m 1 = 1 := by simpa [Fin.sum_univ_two] using (hbel m).2
      rw [hm1 m ⟨hmE, hmB⟩] at hsum
      have h0 : β m 0 = 1 - u 1 := by linarith
      rw [h0]
    have heq0 : ∫⁻ m in E, ENNReal.ofReal (β m 0) ∂(msgLaw G1 σ) = ENNReal.ofReal (1 - u 1) * msgLaw G1 σ E := by
      rw [lintegral_congr_ae hae0, setLIntegral_const]
    exact ⟨(hbc 1 E hE_meas).trans heq1, (hbc 0 E hE_meas).trans heq0⟩
  -- Compute jointLaw for j = 1 on any Ioc q 1 (q ∈ Ico μ₁ 1)
  have hjl1_Ioc : ∀ q ∈ Set.Ico μ₁ 1,
      jointLaw G1 σ {p | p.1.2 = 1 ∧ p.2 ∈ {m : Unit → ℝ | m () ∈ Set.Ioc q 1}} =
        typeLaw G1 {t : ℝ × Fin 2 | t.2 = 1 ∧ t.1 ∈ Set.Ioc q 1} := by
    intro q hq
    let Aq : Set (Unit → ℝ) := {m | m () ∈ Set.Ioc q 1}
    have hAq_meas : MeasurableSet Aq := measurableSet_Ioc.preimage (measurable_pi_apply ())
    rw [jointLaw_G1_slice σ 1 hAq_meas]
    have hs1 : MeasurableSet {t : ℝ × Fin 2 | t.2 = 1} := measurableSet_eq.preimage measurable_snd
    have hsq : MeasurableSet {t : ℝ × Fin 2 | t.2 = 1 ∧ t.1 ∈ Set.Ioc q 1} :=
      hs1.inter (measurableSet_Ioc.preimage measurable_fst)
    have hae_eq : ∫⁻ t in {t : ℝ × Fin 2 | t.2 = 1}, σ t Aq ∂(typeLaw G1) =
        ∫⁻ t, Set.indicator {t : ℝ × Fin 2 | t.2 = 1 ∧ t.1 ∈ Set.Ioc q 1} (fun _ => (1 : ENNReal)) t
          ∂(typeLaw G1) := by
      rw [← lintegral_indicator hs1]
      refine lintegral_congr_ae ?_
      filter_upwards [typeLaw_G1_ae_Icc] with t ht_Icc
      by_cases ht2 : t.2 = 1
      · rcases t with ⟨μ, j⟩
        dsimp only at ht2 ht_Icc ⊢
        subst ht2
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, true_and, ↓reduceIte]
        rw [hσ1 μ ht_Icc, Measure.dirac_apply' _ hAq_meas]
        by_cases hμ : μ ∈ Set.Ioc q 1
        · simp [Aq, mkM, hμ.1, hμ.2]
        · rw [Set.indicator_of_notMem (by simp [Aq, mkM]; simpa using hμ), if_neg (by simpa using hμ)]
      · simp [ht2]
    rw [hae_eq, lintegral_indicator hsq, setLIntegral_one]
  -- Compute jointLaw for j = 0 on A = {m | m () ∈ Ioc μ₁ 1}
  have hjl0_A : jointLaw G1 σ {p | p.1.2 = 0 ∧ p.2 ∈ A} =
      typeLaw G1 {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} := by
    rw [jointLaw_G1_slice σ 0 hA_meas]
    have hs0 : MeasurableSet {t : ℝ × Fin 2 | t.2 = 0} := measurableSet_eq.preimage measurable_snd
    have hsA : MeasurableSet {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} :=
      hs0.inter (measurableSet_Ioc.preimage measurable_fst)
    have hae_eq : ∫⁻ t in {t : ℝ × Fin 2 | t.2 = 0}, σ t A ∂(typeLaw G1) =
        ∫⁻ t, Set.indicator {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} (fun _ => (1 : ENNReal)) t
          ∂(typeLaw G1) := by
      rw [← lintegral_indicator hs0]
      refine lintegral_congr_ae ?_
      filter_upwards [typeLaw_G1_ae_Icc] with t ht_Icc
      by_cases ht2 : t.2 = 0
      · rcases t with ⟨μ, j⟩
        dsimp only at ht2 ht_Icc ⊢
        subst ht2
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, true_and, ↓reduceIte]
        by_cases hμ : μ ≤ μ₁
        · rw [hσ0_Icc μ ⟨ht_Icc.1, hμ⟩]
          simp [show ¬ (μ ∈ Set.Ioc μ₁ 1) from fun h => not_le.mpr h.1 hμ]
        · push Not at hμ
          rw [hσ0_Ioc μ ⟨hμ, ht_Icc.2⟩]
          simp [hμ, ht_Icc.2]
      · simp [ht2]
    rw [hae_eq, lintegral_indicator hsA, setLIntegral_one]
  -- Deduce u 1 = 1 / 2
  have hu1_half : u 1 = 1 / 2 := by
    obtain ⟨h1, h0⟩ := hjl_sub_A hA_meas Set.Subset.rfl
    have h1' := hjl1_Ioc μ₁ ⟨le_rfl, hμ₁_lt_one⟩
    have hts1 := typeLaw_G1_slice 1 measurableSet_Ioc (s := Set.Ioc μ₁ 1)
    have hts0 := typeLaw_G1_slice 0 measurableSet_Ioc (s := Set.Ioc μ₁ 1)
    have hsame : typeLaw G1 {t : ℝ × Fin 2 | t.2 = 1 ∧ t.1 ∈ Set.Ioc μ₁ 1} =
        typeLaw G1 {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} := by
      rw [hts1, hts0]
    have heq_mass : ENNReal.ofReal (u 1) * msgLaw G1 σ A = ENNReal.ofReal (1 - u 1) * msgLaw G1 σ A := by
      rw [← h1, ← h0, h1', hjl0_A, hsame]
    have hA_pos : 0 < msgLaw G1 σ A := by
      by_contra hle
      have hA0 : msgLaw G1 σ A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
      rw [hA0, mul_zero] at h1
      rw [h1', hts1] at h1
      have hpos : 0 < ENNReal.ofReal (1 / 2) * ∫⁻ μ in Set.Ioc μ₁ 1, ENNReal.ofReal (gfun μ) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (gfun_lintegral_Ioc_pos hμ₁_lt_one).ne'
      exact hpos.ne' h1
    have hA_top : msgLaw G1 σ A ≠ ⊤ := (measure_lt_top (msgLaw G1 σ) A).ne
    have hofReal_eq := (ENNReal.mul_left_inj hA_pos.ne' hA_top).mp heq_mass
    have h_eq : u 1 = 1 - u 1 := (ENNReal.ofReal_eq_ofReal_iff (hu_mem 1 zero_le_one).1 (sub_nonneg.mpr hu1_lt_one.le)).mp hofReal_eq
    linarith
  -- For any q ∈ Ioo μ₁ 1, typeLaw-a.e. t with t.2 = 0 ∧ t.1 ∈ Ioc q 1 has σ t Aq = 1
  have hq_ae : ∀ q : ℝ, q ∈ Set.Ioo μ₁ 1 →
      ∀ᵐ t ∂(typeLaw G1), t.2 = 0 → t.1 ∈ Set.Ioc q 1 →
        σ t {m : Unit → ℝ | m () ∈ Set.Ioc q 1} = 1 := by
    intro q hq
    let Aq : Set (Unit → ℝ) := {m | m () ∈ Set.Ioc q 1}
    have hAq_meas : MeasurableSet Aq := measurableSet_Ioc.preimage (measurable_pi_apply ())
    have hAq_sub : Aq ⊆ A := fun m hm => ⟨hq.1.trans hm.1, hm.2⟩
    obtain ⟨h1, h0⟩ := hjl_sub_A hAq_meas hAq_sub
    have h01 : jointLaw G1 σ {p | p.1.2 = 0 ∧ p.2 ∈ Aq} = jointLaw G1 σ {p | p.1.2 = 1 ∧ p.2 ∈ Aq} := by
      rw [h0, h1, hu1_half]; norm_num
    have h1_val := hjl1_Ioc q ⟨hq.1.le, hq.2⟩
    have hts1 := typeLaw_G1_slice 1 measurableSet_Ioc (s := Set.Ioc q 1)
    have hts0 := typeLaw_G1_slice 0 measurableSet_Ioc (s := Set.Ioc q 1)
    have hsame : typeLaw G1 {t : ℝ × Fin 2 | t.2 = 1 ∧ t.1 ∈ Set.Ioc q 1} =
        typeLaw G1 {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc q 1} := by
      rw [hts1, hts0]
    let Sq : Set (ℝ × Fin 2) := {t | t.2 = 0 ∧ t.1 ∈ Set.Ioc q 1}
    have hSq_meas : MeasurableSet Sq :=
      (measurableSet_eq.preimage measurable_snd).inter (measurableSet_Ioc.preimage measurable_fst)
    have hs0 : MeasurableSet {t : ℝ × Fin 2 | t.2 = 0} := measurableSet_eq.preimage measurable_snd
    have h0_eq : jointLaw G1 σ {p | p.1.2 = 0 ∧ p.2 ∈ Aq} =
        ∫⁻ t in Sq, σ t Aq ∂(typeLaw G1) := by
      rw [jointLaw_G1_slice σ 0 hAq_meas, ← lintegral_indicator hs0, ← lintegral_indicator hSq_meas]
      refine lintegral_congr_ae ?_
      filter_upwards [typeLaw_G1_ae_Icc] with t ht_Icc
      by_cases ht2 : t.2 = 0
      · rcases t with ⟨μ, j⟩
        dsimp only at ht2 ht_Icc ⊢
        subst ht2
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, ↓reduceIte]
        by_cases hμ : μ ∈ Set.Ioc q 1
        · rw [if_pos ⟨rfl, hμ⟩]
        · have hμle : μ ≤ q := by
            by_contra hgt
            exact hμ ⟨not_le.mp hgt, ht_Icc.2⟩
          have hzero : σ (μ, 0) Aq = 0 := by
            refine measure_mono_null (fun m hm => ?_) (hopt (μ, 0) ht_Icc)
            intro ⟨hsend, _⟩
            rw [dataset_G1_eq, canSend_mkM_iff] at hsend
            linarith [hm.1, hsend.2, hμle]
          rw [if_neg (fun h => hμ h.2), hzero]
      · simp [Sq, ht2]
    have hint_eq : ∫⁻ t in Sq, σ t Aq ∂(typeLaw G1) = typeLaw G1 Sq := by
      rw [← h0_eq, h01, h1_val, hsame]
    have hint_sub : ∫⁻ t in Sq, (1 - σ t Aq) ∂(typeLaw G1) = 0 := by
      rw [lintegral_sub (Kernel.measurable_coe σ hAq_meas)
        (by rw [hint_eq]; exact (measure_lt_top (typeLaw G1) Sq).ne)
        (ae_of_all _ fun t => (measure_mono (Set.subset_univ Aq)).trans (measure_univ).le)]
      rw [setLIntegral_one, hint_eq, tsub_self]
    have hae_sub : ∀ᵐ t ∂((typeLaw G1).restrict Sq), 1 - σ t Aq = 0 :=
      (lintegral_eq_zero_iff (measurable_const.sub (Kernel.measurable_coe σ hAq_meas))).mp hint_sub
    have hae_Sq : ∀ᵐ t ∂((typeLaw G1).restrict Sq), σ t Aq = 1 := by
      filter_upwards [hae_sub] with t ht
      have hle : σ t Aq ≤ 1 := (measure_mono (Set.subset_univ Aq)).trans (measure_univ).le
      exact le_antisymm hle (tsub_eq_zero_iff_le.mp ht)
    rw [ae_restrict_iff' hSq_meas] at hae_Sq
    filter_upwards [hae_Sq] with t ht ht2 hμ
    exact ht ⟨ht2, hμ⟩
  -- Intersect over rationals q : ℚ and find a good t = (μ, 0) with μ ∈ Ioc μ₁ 1
  have hae_all : ∀ᵐ t ∂(typeLaw G1),
      t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo μ₁ 1 → t.2 = 0 → t.1 ∈ Set.Ioc (q : ℝ) 1 →
        σ t {m : Unit → ℝ | m () ∈ Set.Ioc (q : ℝ) 1} = 1 := by
    refine typeLaw_G1_ae_Icc.and (ae_all_iff.mpr fun q => ?_)
    by_cases hq : (q : ℝ) ∈ Set.Ioo μ₁ 1
    · filter_upwards [hq_ae (q : ℝ) hq] with t ht _ ht2 hμ; exact ht ht2 hμ
    · exact ae_of_all _ fun t hq' => absurd hq' hq
  have hS0_pos : 0 < typeLaw G1 {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} := by
    rw [typeLaw_G1_slice 0 measurableSet_Ioc]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (gfun_lintegral_Ioc_pos hμ₁_lt_one).ne'
  have hex_good : ∃ t : ℝ × Fin 2, t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1 ∧
      t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo μ₁ 1 → t.2 = 0 → t.1 ∈ Set.Ioc (q : ℝ) 1 →
        σ t {m : Unit → ℝ | m () ∈ Set.Ioc (q : ℝ) 1} = 1 := by
    by_contra hnone
    push Not at hnone
    have hsub : {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} ⊆
        {t : ℝ × Fin 2 | ¬ (t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
          ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo μ₁ 1 → t.2 = 0 → t.1 ∈ Set.Ioc (q : ℝ) 1 →
            σ t {m : Unit → ℝ | m () ∈ Set.Ioc (q : ℝ) 1} = 1)} :=
      fun t ht hbad => by
        obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hnone t ht.1 ht.2 hbad.1
        exact hq4 (hbad.2 q hq1 hq2 hq3)
    have hzero : typeLaw G1 {t : ℝ × Fin 2 | t.2 = 0 ∧ t.1 ∈ Set.Ioc μ₁ 1} = 0 :=
      measure_mono_null hsub (ae_iff.mp hae_all)
    exact hS0_pos.ne' hzero
  obtain ⟨⟨μ, j⟩, hj0, hμ_Ioc, hμ_Icc, hq_good⟩ := hex_good
  dsimp only at hj0 hμ_Ioc hμ_Icc hq_good
  subst hj0
  have hlt_null : σ (μ, 0) {m : Unit → ℝ | m () < μ} = 0 := by
    have hsub : {m : Unit → ℝ | m () < μ} ⊆
        ⋃ q : ℚ, if (q : ℝ) ∈ Set.Ioo μ₁ μ then ({m : Unit → ℝ | m () ∈ Set.Ioc (q : ℝ) 1}ᶜ) else ∅ := by
      intro m hm
      obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (max_lt hμ_Ioc.1 hm)
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      have hq_mem : (q : ℝ) ∈ Set.Ioo μ₁ μ := ⟨(le_max_left _ _).trans_lt hql, hqr⟩
      rw [if_pos hq_mem]
      intro hmem
      have hm_lt_q : m () < q := (le_max_right _ _).trans_lt hql
      linarith [hmem.1]
    refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
    by_cases hq : (q : ℝ) ∈ Set.Ioo μ₁ μ
    · rw [if_pos hq]
      have hq_Ioo : (q : ℝ) ∈ Set.Ioo μ₁ 1 := ⟨hq.1, hq.2.trans_le hμ_Ioc.2⟩
      have h1 := hq_good q hq_Ioo rfl ⟨hq.2, hμ_Ioc.2⟩
      have hAq_meas : MeasurableSet {m : Unit → ℝ | m () ∈ Set.Ioc (q : ℝ) 1} :=
        measurableSet_Ioc.preimage (measurable_pi_apply ())
      have hsum := measure_add_measure_compl (μ := σ (μ, 0)) hAq_meas
      rw [h1, measure_univ] at hsum
      exact (ENNReal.add_right_inj (by norm_num : (1 : ENNReal) ≠ ⊤)).mp (hsum.trans (add_zero 1).symm)
    · rw [if_neg hq, measure_empty]
  have hgt_null : σ (μ, 0) {m : Unit → ℝ | μ < m ()} = 0 := by
    refine measure_mono_null (fun m hm => ?_) (hopt (μ, 0) hμ_Icc)
    intro ⟨hsend, _⟩
    rw [dataset_G1_eq, canSend_mkM_iff] at hsend
    have h1 : μ < m () := hm
    have h2 : m () ≤ μ := hsend.2
    linarith
  have hcompl_null2 : σ (μ, 0) {dataset G1 (μ, 0)}ᶜ = 0 := by
    rw [dataset_G1_eq]
    have hsub : {mkM μ}ᶜ ⊆ {m : Unit → ℝ | m () < μ} ∪ {m : Unit → ℝ | μ < m ()} := by
      intro m hm
      rcases lt_trichotomy (m ()) μ with hlt | heq | hgt
      · exact Or.inl hlt
      · exfalso; apply hm; rw [Set.mem_singleton_iff, eq_mkM m, heq]
      · exact Or.inr hgt
    exact measure_mono_null hsub (measure_union_null hlt_null hgt_null)
  have himit_lt : G1.θ 0 < outcomeAt G1 β (dataset G1 (μ, 0)) := by
    rw [dataset_G1_eq]
    change (0 : ℝ) < u μ
    rw [hu_on_Ioc μ hμ_Ioc]
    exact hu1_pos
  exact (himit (μ, 0) hμ_Icc).2.1 himit_lt hcompl_null2

end Counterexample25

theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] (G : Game J D) (hG : MainTextData G),
    ∃ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ), IsImitationEq G σ β ∧
      ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin J,
        {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ σ t {dataset G (μ, k)} ≠ 0}.Finite) := by
  intro H
  obtain ⟨σ, β, hσ, _⟩ := H G1 G1_mainText
  exact no_imitEq_G1 ⟨σ, β, hσ⟩
