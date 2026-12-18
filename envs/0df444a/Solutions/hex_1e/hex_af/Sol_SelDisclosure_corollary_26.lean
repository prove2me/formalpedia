-- Prove2me | solution 1 for SelDisclosure.corollary_26
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:12:38.548307+00:00
-- url     : https://prove2.me/submissions/fba0adb9-8297-4a0d-af5b-f32164d06bed

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_55.hex_13.Def_SelDisclosure_IsICMechanism
import Theorems.hex_e1.hex_a6.Thm_SelDisclosure_claim_24

open MeasureTheory ProbabilityTheory Filter Topology
open SelDisclosure

private lemma postMean_abs_le {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (β : (D → ℝ) → Fin J → ℝ) (hbel : ∀ m, IsBeliefVec (β m)) (m : D → ℝ) :
    |postMean G β m| ≤ ∑ j : Fin J, |G.θ j| := by
  unfold postMean
  calc |∑ j, β m j * G.θ j|
      ≤ ∑ j, |β m j * G.θ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, β m j * |G.θ j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg ((hbel m).1 j)]
    _ ≤ ∑ j, 1 * |G.θ j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hsum : ∑ i, β m i = 1 := (hbel m).2
        calc β m j ≤ ∑ i, β m i :=
              Finset.single_le_sum (fun i _ => (hbel m).1 i) (Finset.mem_univ j)
          _ = 1 := hsum
    _ = ∑ j, |G.θ j| := by simp

private lemma pbe_isIC {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (β : (D → ℝ) → Fin J → ℝ) (hbel : ∀ m, IsBeliefVec (β m)) :
    IsICMechanism G (fun t => outcomeAt G β (dataset G t)) := by
  intro t t' ht ht' hsend
  unfold outcomeAt
  apply csSup_le_csSup
  · refine ⟨∑ j, |G.θ j|, ?_⟩
    rintro _ ⟨m, _, rfl⟩
    exact (abs_le.mp (postMean_abs_le G β hbel m)).2
  · refine ⟨_, 0, ⟨le_rfl, fun d => ?_⟩, rfl⟩
    change 0 ≤ dataset G t d
    exact mul_nonneg ht.1 (G.f_nonneg t.2 d)
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨m, ⟨hm.1, hm.2.trans hsend.2⟩, rfl⟩

private lemma continuous_ur_apply {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur) (j : Fin J) :
    Continuous (fun a => ur a (G.θ j)) := by
  let p : Fin J → ℝ := Pi.single j 1
  have hp : IsBeliefVec p := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [p, Pi.single_apply]
      split_ifs <;> norm_num
    · simp [p]
  have hdiff := (hur p hp).1
  have heq : (fun a => ∑ i, p i * ur a (G.θ i)) = fun a => ur a (G.θ j) := by
    ext a
    simp [p, Pi.single_apply]
  rw [← heq]
  exact hdiff.continuous

private lemma typeLaw_isFinite {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) :
    IsFiniteMeasure (typeLaw G) := by
  constructor
  unfold typeLaw
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hm : ∀ j : Fin J, Measurable (fun μ : ℝ => (μ, j)) := fun j => measurable_id.prodMk measurable_const
  have hterm : ∀ j : Fin J,
      (Measure.map (fun μ : ℝ => (μ, j)) (volume.withDensity fun μ => ENNReal.ofReal (G.g j μ)))
        Set.univ = 1 := by
    intro j
    rw [Measure.map_apply (hm j) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (G.g_integrable j) (ae_of_all _ (G.g_nonneg j)),
      G.g_total j, ENNReal.ofReal_one]
  simp only [hterm, mul_one]
  exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top

private lemma typeLaw_ae_Icc {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) :
    ∀ᵐ t ∂(typeLaw G), t.1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  unfold typeLaw
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hm : Measurable (fun μ : ℝ => (μ, j)) := measurable_id.prodMk measurable_const
  have hset_eq : {a : ℝ × Fin J | a.1 ∉ Set.Icc (0 : ℝ) 1} = (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [hset_eq, Measure.map_apply hm (MeasurableSet.compl (measurableSet_Icc.preimage measurable_fst))]
  have hpre : (fun μ : ℝ => (μ, j)) ⁻¹' (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1)ᶜ =
      (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, withDensity_apply _ (MeasurableSet.compl measurableSet_Icc)]
  have hzero : ∫⁻ a in (Set.Icc (0 : ℝ) 1)ᶜ, ENNReal.ofReal (G.g j a) = 0 := by
    have hcongr : Set.EqOn (fun a => ENNReal.ofReal (G.g j a)) (fun _ => 0) (Set.Icc (0 : ℝ) 1)ᶜ := by
      intro a ha; dsimp only; rw [G.g_support j a ha, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun (MeasurableSet.compl measurableSet_Icc) hcongr]
    simp
  rw [hzero, mul_zero]

private lemma eqReceiverPayoff_eq_mechValue {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsPBE G σ β) :
    eqReceiverPayoff G ur σ β = mechValue G ur (fun t => outcomeAt G β (dataset G t)) := by
  rcases hσ with ⟨hmk, hbel, ⟨hmeas, _⟩, hopt⟩
  have := typeLaw_isFinite G
  have := hmk
  have hcont : ∀ j : Fin J, Continuous (fun a => ur a (G.θ j)) :=
    fun j => continuous_ur_apply G ur hur j
  have hpm_meas : Measurable (postMean G β) :=
    Finset.measurable_sum Finset.univ fun j _ => (hmeas j).mul measurable_const
  have hfun_meas : Measurable (fun p : (ℝ × Fin J) × (D → ℝ) => ur (postMean G β p.2) (G.θ p.1.2)) := by
    have heq : (fun p : (ℝ × Fin J) × (D → ℝ) => ur (postMean G β p.2) (G.θ p.1.2)) =
        fun p => ∑ j : Fin J, if p.1.2 = j then ur (postMean G β p.2) (G.θ j) else 0 := by
      ext p
      simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ => Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_eq.preimage measurable_snd).preimage measurable_fst
    · exact (hcont j).measurable.comp (hpm_meas.comp measurable_snd)
  let M : ℝ := ∑ j : Fin J, |G.θ j|
  have hbd_each : ∀ j : Fin J, ∃ C : ℝ, ∀ a ∈ Set.Icc (-M) M, |ur a (G.θ j)| ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := (isCompact_Icc.image (hcont j).abs).bddAbove
    refine ⟨C, fun a ha => hC ⟨a, ha, rfl⟩⟩
  choose C hC using hbd_each
  have hint : Integrable (fun p : (ℝ × Fin J) × (D → ℝ) => ur (postMean G β p.2) (G.θ p.1.2))
      (typeLaw G ⊗ₘ σ) := by
    refine Integrable.of_bound hfun_meas.aestronglyMeasurable (∑ j : Fin J, max (C j) 0) ?_
    refine ae_of_all _ fun p => ?_
    have hpm_mem : postMean G β p.2 ∈ Set.Icc (-M) M :=
      abs_le.mp (postMean_abs_le G β hbel p.2)
    rw [Real.norm_eq_abs]
    calc |ur (postMean G β p.2) (G.θ p.1.2)|
        ≤ C p.1.2 := hC p.1.2 (postMean G β p.2) hpm_mem
      _ ≤ max (C p.1.2) 0 := le_max_left _ _
      _ ≤ ∑ j : Fin J, max (C j) 0 :=
          Finset.single_le_sum (fun j _ => le_max_right _ _) (Finset.mem_univ p.1.2)
  unfold eqReceiverPayoff jointLaw mechValue
  rw [Measure.integral_compProd hint]
  refine integral_congr_ae ?_
  filter_upwards [typeLaw_ae_Icc G] with t ht
  have hσ_ae : ∀ᵐ m ∂(σ t), postMean G β m = outcomeAt G β (dataset G t) := by
    have h0 := hopt t ht
    rw [← ae_iff] at h0
    filter_upwards [h0] with m hm
    apply le_antisymm
    · unfold outcomeAt
      refine le_csSup ⟨M, by rintro _ ⟨m', _, rfl⟩; exact (abs_le.mp (postMean_abs_le G β hbel m')).2⟩
        ⟨m, hm.1, rfl⟩
    · unfold outcomeAt
      refine csSup_le ⟨_, 0, ⟨le_rfl, fun d => mul_nonneg ht.1 (G.f_nonneg t.2 d)⟩, rfl⟩ ?_
      rintro _ ⟨m', hm', rfl⟩
      exact hm.2 m' hm'
  have hcongr : ∫ m, ur (postMean G β m) (G.θ t.2) ∂(σ t) =
      ∫ m, ur (outcomeAt G β (dataset G t)) (G.θ t.2) ∂(σ t) :=
    integral_congr_ae (hσ_ae.mono fun m hm => by dsimp only; rw [hm])
  rw [hcongr, integral_const, smul_eq_mul, measureReal_def, measure_univ]
  simp

theorem solution {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β) :
    ∀ (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ), IsPBE G σ' β' →
      eqReceiverPayoff G ur σ' β' ≤ eqReceiverPayoff G ur σ β := by
  intro σ' β' hσ'
  rw [eqReceiverPayoff_eq_mechValue G ur hur σ' β' hσ',
      eqReceiverPayoff_eq_mechValue G ur hur σ β hσ.1]
  exact (claim_24 G hG ur hur σ β hσ).2 _ (pbe_isIC G β' hσ'.2.1)
