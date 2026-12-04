-- Prove2me | solution 2 for Kyprianou.Ch06.excursionPointProcessWithPossibleKillingV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:23:52.992159+00:00
-- url     : https://prove2.me/submissions/cae9401b-fe24-483c-b711-4b2bd82d3399

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_4f.hex_4c.Def_SimpleExcursionConfiguration
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Definitions.hex_96.hex_40.Def_TerminalConsistency
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Theorems.hex_86.hex_95.Thm_Kyprianou_Ch02_abstractPRMRestrictionV8
import Theorems.hex_18.hex_48.Thm_Kyprianou_Ch06_markedPoissonFirstArrivalSurvivalAndRestriction
import Theorems.hex_c7.hex_e3.Thm_Kyprianou_Ch06_markedPoissonPositiveRateFirstMarkIndependence
import Theorems.hex_a9.hex_2e.Thm_ProbabilityTheory_indepFun_poissonRandomMeasure_families
import Theorems.hex_8d.hex_42.Thm_abstractPoissonFiniteDisjointCountsV9
import Theorems.hex_17.hex_82.Thm_atomicMeasureEqualityTransfersByCountableTestsV9
import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Theorems.hex_79.hex_62.Thm_finiteAtomicRectangleCountsAreMarkedPoissonV9
import Theorems.hex_8d.hex_87.Thm_finiteLethalTimeMarkPoissonRectangleLawV9
import Theorems.hex_7f.hex_19.Thm_finiteRateLethalFirstPointTailMarkFactorisationV9
import Theorems.hex_6f.hex_62.Thm_firstLethalAtomMeasurableFromBoundedWindowHitTestsV9
import Theorems.hex_46.hex_d5.Thm_firstLethalTailMarkEventFactorsThroughRestrictedMeasureV9
import Theorems.hex_a4.hex_9d.Thm_firstLocallyFiniteMarkDetectedByCountableRacesV9
import Theorems.hex_38.hex_11.Thm_jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9
import Theorems.hex_ac.hex_a9.Thm_jointPrefixLawSelectedByFiniteClockChoiceV9
import Theorems.hex_c5.hex_99.Thm_jointSurvivingPrefixLawFromTailRectanglesV9
import Theorems.hex_4f.hex_73.Thm_locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9
import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Theorems.hex_05.hex_63.Thm_markedKillingGraphIdentifiesFirstInfiniteExcursionV9
import Theorems.hex_54.hex_1a.Thm_measurableFirstAtomOfFiniteLethalPointRepresentationV9
import Theorems.hex_57.hex_38.Thm_measurableFirstLethalAtomGraphFromRationalRacesV9
import Theorems.hex_df.hex_63.Thm_normalizeLethalAtomicRepresentationOffMeasurableNullSetV9
import Theorems.hex_e7.hex_43.Thm_poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
import Theorems.hex_e6.hex_3f.Thm_positiveKillingFirstPointMatchesEveryTerminalMarkTestV9
import Theorems.hex_32.hex_31.Thm_simpleLocalTimePoissonFamilyV10
import Theorems.hex_5d.hex_ab.Thm_simpleLocallyFinitePointGeometryTransfersByLawV10
import Theorems.hex_b7.hex_91.Thm_stoppedExcursionFiniteMarkIntensityV9
import Theorems.hex_a1.hex_e0.Thm_stoppedExcursionLifetimeTerminalAndPriorRectangleV9
import Theorems.hex_bd.hex_bc.Thm_stoppedExcursionSurvivingPrefixLawOnSimpleReferenceV10
import Theorems.hex_60.hex_c4.Thm_stoppedExcursionTerminalIntensityFromMarkLawV9
import Theorems.hex_5b.hex_90.Thm_zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9
import Theorems.hex_da.hex_a2.Thm_zeroKillingPRMFromLinkedCouplingAndPointsV8
import Mathlib
import Theorems.hex_07.hex_6e.Thm_Kyprianou_Ch06_Bridges_zeroProcessCanonicalExcursionLawV2
import Theorems.hex_3f.hex_a9.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionLifetimeExponentialLawV2
import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
import Theorems.hex_aa.hex_23.Thm_Kyprianou_Ch06_canonicalTerminalExcursionInfiniteV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
import Theorems.hex_dc.hex_55.Thm_Kyprianou_Ch06_Bridges_finiteLongExcursionMarksBeforeSurvivingLabelV2
import Theorems.hex_e7.hex_99.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionStrictTailRegenerationV2
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_33.hex_c6.Thm_Kyprianou_Ch06_Bridges_liftValidIndexedExcursionV2
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
open MeasureTheory Filter Function Set Kyprianou.Ch06
open scoped NNReal ENNReal
open MeasureTheory Filter Kyprianou.Ch06 Set
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal
open MeasureTheory Set
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch06
open MeasureTheory Set Filter
open MeasureTheory Set Filter Function
open MeasureTheory Set Function Kyprianou.Ch06
open MeasureTheory Set Filter Function Kyprianou.Ch06

/- From stopped_combined_intensity.v1.lean -/
private theorem stoppedExcursionIntensitySplitV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term) (hConfig : Measurable config)
    (q : ℝ) (hq : 0 ≤ q) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧ excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite)) :
    let I := {a : ExcursionMarkV2 | excursionLifetimeV2 a = ⊤}
    let Q (t : NNReal) := (P {w | (t:WithTop NNReal) < life w})⁻¹ • P.restrict {w | (t:WithTop NNReal) < life w}
    MeasurableSet I ∧ ∃ (νf νk : Measure ExcursionMarkV2),
      SigmaFinite νf ∧ IsFiniteMeasure νk ∧ νf I = 0 ∧ νk Iᶜ = 0 ∧
      νk univ = ENNReal.ofReal q ∧ (νf+νk) I = ENNReal.ofReal q ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B →
        νk B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B}) ∧
      (∀ (B : Set ExcursionMarkV2), MeasurableSet B →
        ∀ δ : NNReal, 0 < δ → (∀ b ∈ B, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) →
        νf B ≠ ⊤ ∧ ∀ t : NNReal,
          Q t {w | config w {a : NNReal × ExcursionMarkV2 | a.1 ≤ t ∧ a.2 ∈ B} = 0} =
            ENNReal.ofReal (Real.exp (-(νf B).toReal * (t:ℝ)))) := by
  dsimp only
  have hζ : Measurable excursionLifetimeV2 := by
    letI : MeasurableSpace (Option NNReal) := Kyprianou.Ch06.instMeasurableOptionExcursionV2
    exact (measurable_fst.comp measurable_snd).comp measurable_subtype_coe
  let I := {a : ExcursionMarkV2 | excursionLifetimeV2 a = ⊤}
  have hI : MeasurableSet I := measurableSet_eq_fun hζ measurable_const
  obtain ⟨νf,hf,hf0,_,hwin⟩ :=
    stoppedExcursionFiniteMarkIntensityV9 P life term config hLife hConfig q hSurv hReg hPoints
  obtain ⟨νk,hkm,hk0,hlaw⟩ :=
    stoppedExcursionTerminalIntensityFromMarkLawV9 P life term hTerm q hq hSurv hTerminal
      excursionSomeMeasurableEmbeddingV9 hI
  have hFin : IsFiniteMeasure νk := ⟨by rw [hkm]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hI,νf,νk,hf,hFin,hf0,hk0,hkm,?_,hlaw,hwin⟩
  have he : νk I = νk univ := by
    have hu := measure_add_measure_compl (μ := νk) hI
    rw [show νk Iᶜ = 0 from hk0,add_zero] at hu
    exact hu
  rw [Measure.add_apply,show νf I = 0 from hf0,zero_add,he,hkm]


/- From nonempty_excursion_mark.v1.lean -/
private noncomputable def sampleFiniteExcursionMarkV8 : ExcursionMarkV2 := by
  let f : NNReal → ℝ := fun r => if r < 1 then -1 else 0
  let d : ENNReal := ⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < 1},
    ENNReal.ofReal (-f r.1)
  refine ⟨(f,1,d,some 0), ?_⟩
  change 0 < (1 : WithTop NNReal) ∧
    (∀ r : NNReal, 0 < r → (r : WithTop NNReal) < 1 → f r < 0) ∧
    (∀ r : NNReal, ContinuousWithinAt f (Ici r) r) ∧
    (∀ r : NNReal, 0 < r → ∃ y, Tendsto f (nhdsWithin r (Iio r)) (nhds y)) ∧
    d = _ ∧ _
  refine ⟨by exact WithTop.coe_lt_coe.mpr (show (0 : NNReal) < 1 by norm_num), ?_, ?_, ?_, rfl, ?_⟩
  · intro r _ hr
    have hh : r < 1 := WithTop.coe_lt_coe.mp hr
    simp [f,hh]
  · intro r
    by_cases hr : r < 1
    · have hx : ∀ᶠ u : NNReal in nhdsWithin r (Ici r), f u = -1 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with u hu
        exact if_pos hu
      have ht : Tendsto f (nhdsWithin r (Ici r)) (nhds (-1 : ℝ)) :=
        tendsto_const_nhds.congr' (hx.mono (fun _ he => he.symm))
      simpa only [ContinuousWithinAt, f, if_pos hr] using ht
    · have hx : ∀ᶠ u : NNReal in nhdsWithin r (Ici r), f u = 0 := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact if_neg (not_lt_of_ge ((le_of_not_gt hr).trans hu))
      have ht : Tendsto f (nhdsWithin r (Ici r)) (nhds (0 : ℝ)) :=
        tendsto_const_nhds.congr' (hx.mono (fun _ he => he.symm))
      simpa only [ContinuousWithinAt, f, if_neg hr] using ht
  · intro r _
    by_cases hr : r ≤ 1
    · refine ⟨-1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (if_pos (hu.trans_le hr)).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge hr))] with u hu
      exact (if_neg (not_lt_of_ge hu.le)).symm
  · change (if (1 : WithTop NNReal) = ⊤ then _ else _) 
    simp only [WithTop.one_ne_top, if_false, WithTop.untopD_one]
    have hf : f 1 = 0 := if_neg (lt_irrefl 1)
    refine ⟨by simp [hf], by simp [hf] <;> rfl, ?_⟩
    intro r hr
    rw [hf]
    exact if_neg (not_lt_of_ge hr)

private theorem canonicalExcursionMarkSpaceNonemptyV9 : Nonempty ExcursionMarkV2 := by
  exact ⟨sampleFiniteExcursionMarkV8⟩


/- From combo.inline2.lean -/
private theorem finiteRateMarkedPoissonLocallyFiniteChronologicallyV10
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : Measure NNReal) (ν : Measure E)
    [IsFiniteMeasure ν] (hτ : ∀ n : ℕ, τ (Iic (n : NNReal)) ≠ ⊤)
    (N : Ω → Measure (NNReal × E)) (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (τ.prod ν) N) :
    ∀ᵐ w ∂P, ∀ A : Set (NNReal × E), N w = Measure.sum (fun a : A => Measure.dirac a.val) →
      ∀ t : NNReal, {a ∈ A | a.1 ≤ t}.Finite := by
  let U (k : ℕ) := Iic (k : NNReal) ×ˢ (univ : Set E)
  have hU (k : ℕ) : MeasurableSet (U k) := measurableSet_Iic.prod MeasurableSet.univ
  have hf (k : ℕ) : τ.prod ν (U k) ≠ ⊤ := by
    dsimp only [U]; rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (hτ k) (measure_ne_top _ _)
  have hr := ae_all_iff.mpr (fun k => poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
    P (τ.prod ν) N hN (U k) (hU k) (hf k))
  filter_upwards [hr] with w hw
  intro A hA t
  obtain ⟨k,hk⟩ := exists_nat_ge t
  exact (hw k A hA).subset (fun x hx => ⟨hx.1,hx.2.trans hk,trivial⟩)


private theorem separateMarkedPoissonIntensitiesV10
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : Measure NNReal) [SigmaFinite τ]
    (νf νi : Measure E) [SigmaFinite νf] [IsFiniteMeasure νi]
    (I : Set E) (hI : MeasurableSet I) (hf : νf I = 0) (hi : νi Iᶜ = 0)
    (N : Ω → Measure (NNReal × E))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (τ.prod (νf+νi)) N) :
    let Fin := (univ : Set NNReal) ×ˢ Iᶜ
    let Inf := (univ : Set NNReal) ×ˢ I
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (τ.prod νf) (fun w => (N w).restrict Fin) ∧
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (τ.prod νi) (fun w => (N w).restrict Inf) := by
  have hf' : νf.restrict I = 0 := Measure.restrict_eq_zero.mpr hf
  have hi' : νi.restrict Iᶜ = 0 := Measure.restrict_eq_zero.mpr hi
  have hf'' : νf.restrict Iᶜ = νf := by
    simpa [hf'] using (Measure.restrict_compl_add_restrict (μ := νf) hI)
  have hi'' : νi.restrict I = νi := by
    simpa [hi'] using (Measure.restrict_add_restrict_compl (μ := νi) hI)
  have f := Kyprianou.Ch02.abstractPRMRestrictionV8 P (τ.prod (νf+νi)) N hN
    ((univ : Set NNReal) ×ˢ Iᶜ) (MeasurableSet.univ.prod hI.compl)
  have i := Kyprianou.Ch02.abstractPRMRestrictionV8 P (τ.prod (νf+νi)) N hN
    ((univ : Set NNReal) ×ˢ I) (MeasurableSet.univ.prod hI)
  simp only [← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_add,hf',hi',hf'',hi'',add_zero,zero_add] at f i
  exact ⟨f,i⟩


private theorem nonnegativeLocalTimeLebesgueIicV10 (s : NNReal) :
    (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))) (Iic s) = (s : ENNReal) := by
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  have he : Real.toNNReal ⁻¹' Iic s ∩ Ici (0 : ℝ) = Icc (0 : ℝ) (s : ℝ) := by
    ext x
    change (x.toNNReal ≤ s ∧ 0 ≤ x) ↔ 0 ≤ x ∧ x ≤ (s:ℝ)
    rw [Real.toNNReal_le_iff_le_coe]
    exact and_comm
  rw [he,Real.volume_Icc,sub_zero,ENNReal.ofReal_coe_nnreal]


private theorem finiteMeasureLawsDeterminedByFiniteEvaluationBoundsV9
    {E : Type} [MeasurableSpace E] (P Q : Measure (Measure E)) [IsFiniteMeasure P]
    (hEq : ∀ F : Finset ({s : Set E // MeasurableSet s} × ENNReal),
      P {μ | ∀ i ∈ F, μ i.1.val ≤ i.2} =
      Q {μ | ∀ i ∈ F, μ i.1.val ≤ i.2}) : P = Q := by
  classical
  let I := {s : Set E // MeasurableSet s} × ENNReal
  let V (F : Finset I) : Set (Measure E) := {μ | ∀ i ∈ F, μ i.1.val ≤ i.2}
  let C : Set (Set (Measure E)) := Set.range V
  have hCm (F : Finset I) : MeasurableSet (V F) := by
    have hV : V F = ⋂ i : F, {μ : Measure E | μ i.val.1.val ≤ i.val.2} := by
      ext μ
      simp only [V,Set.mem_ofPred_eq,Set.mem_iInter,Subtype.forall]
    rw [hV]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_le (Measure.measurable_coe i.val.1.property) measurable_const)
  have hpi : IsPiSystem C := by
    rintro _ ⟨F,rfl⟩ _ ⟨G,rfl⟩ _
    refine ⟨F ∪ G,?_⟩
    ext μ
    simp only [V,Set.mem_ofPred_eq,Set.mem_inter_iff,Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨h,h'⟩ i (hi|hi)
      · exact h i hi
      · exact h' i hi
  have hgen : (inferInstance : MeasurableSpace (Measure E)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change (⨆ s : Set E, ⨆ (_ : MeasurableSet s), MeasurableSpace.comap
        (fun μ : Measure E => μ s) (borel ENNReal)) ≤ _
      apply iSup_le
      intro s
      apply iSup_le
      intro hs
      rw [borel_eq_generateFrom_Iic,MeasurableSpace.comap_generateFrom]
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
      refine ⟨{(⟨s,hs⟩,b)},?_⟩
      ext μ
      simp [V]
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨F,rfl⟩
      exact hCm F
  have hU : V ∅ = Set.univ := by ext μ; simp [V]
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ : Nat => (Set.univ : Set (Measure E))) hgen hpi
    (show (⋃ _ : Nat, (Set.univ : Set (Measure E))) = Set.univ from Set.iUnion_const Set.univ) (fun _ => ⟨∅,hU⟩) (fun _ => measure_ne_top _ _) (by rintro _ ⟨F,rfl⟩; exact hEq F)
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem poissonFamilyDisjointRestrictionJointLawV9
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Nonempty E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E) [SigmaFinite m]
    (K : Nat → Ω → Nat) (Y : Nat → Nat → Ω → E)
    (hFamily : IsPoissonPointFamily K Y m P)
    (hPrm : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m (poissonRandomMeasure K Y))
    (R S : Set E) (hR : MeasurableSet R) (hS : MeasurableSet S) (hRS : Disjoint R S) :
    let U (w : Ω) := (poissonRandomMeasure K Y w).restrict R
    let V (w : Ω) := (poissonRandomMeasure K Y w).restrict S
    Measure.map (fun w => (U w,V w)) P = (Measure.map U P).prod (Measure.map V P) := by
  classical
  dsimp only
  let N := poissonRandomMeasure K Y
  let cut (R : Set E) (w : Ω) := (N w).restrict R
  have hCut (R : Set E) (hR : MeasurableSet R) : Measurable (cut R) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simpa only [cut,Measure.restrict_apply hA] using hPrm.1.1 (A ∩ R) (hA.inter hR)
  let U := cut R
  let V := cut S
  have hu : Measurable U := hCut R hR
  have hv : Measurable V := hCut S hS
  let I := {A : Set E // MeasurableSet A} × ENNReal
  let Bnd (F : Finset I) : Set (Measure E) := {μ | ∀ i ∈ F, μ i.1.val ≤ i.2}
  have hBnd (F : Finset I) : MeasurableSet (Bnd F) := by
    have he : Bnd F = ⋂ i : F, {μ : Measure E | μ i.val.1.val ≤ i.val.2} := by
      ext μ
      simp only [Bnd,Set.mem_ofPred_eq,Set.mem_iInter,Subtype.forall]
    rw [he]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_le (Measure.measurable_coe i.val.1.property) measurable_const)
  let good (R : Set E) (F : Finset I) := F.filter (fun i => m (i.1.val ∩ R) ≠ ⊤)
  let bad (R : Set E) (F : Finset I) :=
    ∃ i ∈ F, m (i.1.val ∩ R) = ⊤ ∧ i.2 ≠ ⊤
  have hZero (R : Set E) (hR : MeasurableSet R) (F : Finset I) (hb : bad R F) :
      P (cut R ⁻¹' Bnd F) = 0 := by
    obtain ⟨i,hi,ht,hb⟩ := hb
    have hInf := hPrm.1.2.2.2.1 (i.1.val ∩ R) (i.1.property.inter hR) ht
    apply measure_mono_null _ (ae_iff.mp hInf)
    intro w hw
    change (∀ j ∈ F, (N w).restrict R j.1.val ≤ j.2) at hw
    have he := hw i hi
    rw [Measure.restrict_apply i.1.property] at he
    intro h
    exact hb (top_le_iff.mp (h.symm.trans_le he))
  have hGood (R : Set E) (F : Finset I) (hb : ¬ bad R F) : Bnd F ∘ cut R = Bnd (good R F) ∘ cut R := by
    funext w
    apply propext
    change (∀ i ∈ F, cut R w i.1.val ≤ i.2) ↔ ∀ i ∈ good R F, cut R w i.1.val ≤ i.2
    constructor
    · intro h i hi
      exact h i (Finset.mem_filter.mp hi).1
    · intro h i hi
      by_cases hf : m (i.1.val ∩ R) ≠ ⊤
      · exact h i (Finset.mem_filter.mpr ⟨hi,hf⟩)
      · have htop : i.2 = ⊤ := by
          by_contra hn
          exact hb ⟨i,hi,not_ne_iff.mp hf,hn⟩
        rw [htop]
        exact le_top
  have hFactor (F G : Finset I) :
      P (U ⁻¹' Bnd F ∩ V ⁻¹' Bnd G) = P (U ⁻¹' Bnd F) * P (V ⁻¹' Bnd G) := by
    by_cases hF : bad R F
    · have h0 : P (U ⁻¹' Bnd F) = 0 := hZero R hR F hF
      rw [h0,zero_mul]
      exact measure_mono_null (Set.inter_subset_left) h0
    by_cases hG : bad S G
    · have h0 : P (V ⁻¹' Bnd G) = 0 := hZero S hS G hG
      rw [h0,mul_zero]
      exact measure_mono_null (Set.inter_subset_right) h0
    let F' := good R F
    let G' := good S G
    have hU : U ⁻¹' Bnd F = U ⁻¹' Bnd F' := hGood R F hF
    have hV : V ⁻¹' Bnd G = V ⁻¹' Bnd G' := hGood S G hG
    rw [hU,hV]
    let A (i : F') := i.val.1.val ∩ R
    let C (i : G') := i.val.1.val ∩ S
    have hA (i : F') : MeasurableSet (A i) := i.val.1.property.inter hR
    have hC (i : G') : MeasurableSet (C i) := i.val.1.property.inter hS
    have hAf (i : F') : m (A i) < ⊤ := lt_top_iff_ne_top.mpr (Finset.mem_filter.mp i.property).2
    have hCf (i : G') : m (C i) < ⊤ := lt_top_iff_ne_top.mpr (Finset.mem_filter.mp i.property).2
    have hd (i : F') (j : G') : Disjoint (A i) (C j) :=
      hRS.mono Set.inter_subset_right Set.inter_subset_right
    have hi := ProbabilityTheory.indepFun_poissonRandomMeasure_families hFamily hA hC hAf hCf hd
    let A' : Set (F' → ENNReal) := {x | ∀ i, x i ≤ i.val.2}
    let C' : Set (G' → ENNReal) := {x | ∀ i, x i ≤ i.val.2}
    have hAm : MeasurableSet A' := by
      have he : A' = ⋂ i : F', {x | x i ≤ i.val.2} := by ext x; simp [A']
      rw [he]
      exact MeasurableSet.iInter (fun i => measurableSet_le (measurable_pi_apply i) measurable_const)
    have hCm : MeasurableSet C' := by
      have he : C' = ⋂ i : G', {x | x i ≤ i.val.2} := by ext x; simp [C']
      rw [he]
      exact MeasurableSet.iInter (fun i => measurableSet_le (measurable_pi_apply i) measurable_const)
    have h1 : (fun w i => N w (A i)) ⁻¹' A' = U ⁻¹' Bnd F' := by
      ext w
      change (∀ i : F', N w (A i) ≤ i.val.2) ↔ ∀ i ∈ F', (N w).restrict R i.1.val ≤ i.2
      simp only [Subtype.forall,A]
      constructor
      · intro h i hi
        simpa only [Measure.restrict_apply i.1.property] using h i hi
      · intro h i hi
        simpa only [Measure.restrict_apply i.1.property] using h i hi
    have h2 : (fun w i => N w (C i)) ⁻¹' C' = V ⁻¹' Bnd G' := by
      ext w
      change (∀ i : G', N w (C i) ≤ i.val.2) ↔ ∀ i ∈ G', (N w).restrict S i.1.val ≤ i.2
      simp only [Subtype.forall,C]
      constructor
      · intro h i hi
        simpa only [Measure.restrict_apply i.1.property] using h i hi
      · intro h i hi
        simpa only [Measure.restrict_apply i.1.property] using h i hi
    have h := hi.measure_inter_preimage_eq_mul A' C' hAm hCm
    change P ((fun w i => N w (A i)) ⁻¹' A' ∩ (fun w i => N w (C i)) ⁻¹' C') = _ at h
    rw [h1,h2] at h
    exact h
  have extendLeft (G : Finset I) (A : Set (Measure E)) (hA : MeasurableSet A) :
      P (U ⁻¹' A ∩ V ⁻¹' Bnd G) = P (U ⁻¹' A) * P (V ⁻¹' Bnd G) := by
    have he : Measure.map U (P.restrict (V ⁻¹' Bnd G)) =
        P (V ⁻¹' Bnd G) • Measure.map U P := by
      apply finiteMeasureLawsDeterminedByFiniteEvaluationBoundsV9
      intro F
      change (Measure.map U (P.restrict (V ⁻¹' Bnd G))) (Bnd F) = _
      rw [Measure.map_apply hu (hBnd F),Measure.restrict_apply (hu (hBnd F)),
        Measure.smul_apply,smul_eq_mul,Measure.map_apply hu (hBnd F),
        hFactor F G,mul_comm]
    have h := congrArg (fun μ : Measure (Measure E) => μ A) he
    change (Measure.map U (P.restrict (V ⁻¹' Bnd G))) A =
      (P (V ⁻¹' Bnd G) • Measure.map U P) A at h
    rw [Measure.map_apply hu hA,Measure.restrict_apply (hu hA),Measure.smul_apply,smul_eq_mul,
      Measure.map_apply hu hA,mul_comm] at h
    exact h
  letI : IsProbabilityMeasure (Measure.map V P) := Measure.isProbabilityMeasure_map hv.aemeasurable
  change Measure.map (fun w => (U w,V w)) P = (Measure.map U P).prod (Measure.map V P)
  apply Measure.ext_prod
  intro A B hA hB
  have he : Measure.map V (P.restrict (U ⁻¹' A)) =
      P (U ⁻¹' A) • Measure.map V P := by
    apply finiteMeasureLawsDeterminedByFiniteEvaluationBoundsV9
    intro G
    change (Measure.map V (P.restrict (U ⁻¹' A))) (Bnd G) = _
    rw [Measure.map_apply hv (hBnd G),Measure.restrict_apply (hv (hBnd G)),
      Measure.smul_apply,smul_eq_mul,Measure.map_apply hv (hBnd G),
      Set.inter_comm,extendLeft G A hA]
  have h := congrArg (fun μ : Measure (Measure E) => μ B) he
  change (Measure.map V (P.restrict (U ⁻¹' A))) B = (P (U ⁻¹' A) • Measure.map V P) B at h
  rw [Measure.map_apply hv hB,Measure.restrict_apply (hv hB),Measure.smul_apply,smul_eq_mul,
    Measure.map_apply hv hB,Set.inter_comm] at h
  rw [Measure.map_apply (hu.prodMk hv) (hA.prod hB),Measure.prod_prod,
    Measure.map_apply hu hA,Measure.map_apply hv hB]
  exact h


private theorem restrictDiracSetSumEqualsIntersectedPointSetV9
    {E : Type} [MeasurableSpace E] (A R : Set E) (hR : MeasurableSet R) :
    (Measure.sum (fun a : A => Measure.dirac a.val)).restrict R =
      Measure.sum (fun a : ↑(A ∩ R) => Measure.dirac a.val) := by
  classical
  ext B hB
  rw [Measure.restrict_apply hB,Measure.sum_apply _ (hB.inter hR),Measure.sum_apply _ hB]
  let U : Set A := {a | a.val ∈ R}
  have he (a : A) : Measure.dirac a.val (B ∩ R) =
      U.indicator (fun a : A => Measure.dirac a.val B) a := by
    simp_rw [Measure.dirac_apply' _ (hB.inter hR),Measure.dirac_apply' _ hB]
    by_cases ha : a.val ∈ R <;> by_cases hb : a.val ∈ B <;> simp [U,ha,hb]
  simp_rw [he]
  rw [← tsum_subtype]
  let e : U ≃ ↑(A ∩ R) :=
    { toFun := fun a => ⟨a.val.val,a.val.property,a.property⟩
      invFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
      left_inv := fun a => rfl
      right_inv := fun a => rfl }
  exact e.tsum_eq (fun a : ↑(A ∩ R) => Measure.dirac a.val B)

private theorem simpleSplitMarkedPoissonReferenceV10
    (E : Type) [MeasurableSpace E] [Nonempty E]
    (νf νi : Measure E) [SigmaFinite νf] [IsFiniteMeasure νi]
    (I : Set E) (hI : MeasurableSet I) (hf : νf I = 0) (hi : νi Iᶜ = 0) :
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    ∃ (sf : SigmaFinite τ),
      letI : SigmaFinite τ := sf
      ∃ (W : Type) (measW : MeasurableSpace W),
        letI : MeasurableSpace W := measW
        ∃ (R : Measure W) (pr : IsProbabilityMeasure R),
          letI : IsProbabilityMeasure R := pr
          ∃ N : W → Measure (NNReal × E),
            let F := fun w => (N w).restrict (Prod.snd ⁻¹' Iᶜ)
            let K := fun w => (N w).restrict (Prod.snd ⁻¹' I)
            Measurable N ∧ Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod (νf+νi)) N ∧
            Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod νf) F ∧
            Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod νi) K ∧
            Measure.map (fun w => (F w,K w)) R = (Measure.map F R).prod (Measure.map K R) ∧
            (∀ᵐ w ∂ R, ∃ A : Set (NNReal × E), A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
              (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val)) ∧
            (∀ᵐ w ∂ R, ∃ A : Set (NNReal × E), (∀ a ∈ A, 0 < a.1) ∧ Set.InjOn Prod.fst A ∧
              F w = Measure.sum (fun a : A => Measure.dirac a.val)) ∧
            (∀ᵐ w ∂ R, ∃ A : Set (NNReal × E), (∀ a ∈ A, 0 < a.1 ∧ a.2 ∈ I) ∧
              (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧ (∀ s : NNReal, {a ∈ A | a.1 ≤ s}.Finite) ∧
              K w = Measure.sum (fun a : A => Measure.dirac a.val)) := by
  classical
  dsimp only
  let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
  obtain ⟨sf,W,wM,R,hR,counts,Y,hFamily,hN,hV,hRep⟩ :=
    simpleLocalTimePoissonFamilyV10 E (νf+νi)
  letI : SigmaFinite τ := sf
  letI : MeasurableSpace W := wM
  letI : IsProbabilityMeasure R := hR
  let N := poissonRandomMeasure counts Y
  let Uf : Set (NNReal × E) := Prod.snd ⁻¹' Iᶜ
  let Ui : Set (NNReal × E) := Prod.snd ⁻¹' I
  have hmF : MeasurableSet Uf := measurable_snd hI.compl
  have hmI : MeasurableSet Ui := measurable_snd hI
  have hsplit := separateMarkedPoissonIntensitiesV10 R τ νf νi I hI hf hi N hV
  simp only [Set.univ_prod] at hsplit
  have hInd := poissonFamilyDisjointRestrictionJointLawV9 R (τ.prod (νf+νi)) counts Y hFamily hV Uf Ui hmF hmI
    (Set.disjoint_left.mpr fun _ h1 h2 => h1 h2)
  refine ⟨sf,W,wM,R,hR,N,hN,hV,hsplit.1,hsplit.2,hInd,hRep,?_,?_⟩
  · filter_upwards [hRep] with w ⟨A,hA,hp,hs,he⟩
    refine ⟨A ∩ Uf, fun a ha => hp a ha.1, fun a ha b hb hab => hs a ha.1 b hb.1 hab,?_⟩
    simp only [N] at *
    rw [he,restrictDiracSetSumEqualsIntersectedPointSetV9 _ _ hmF]
  · have hfinit := finiteRateMarkedPoissonLocallyFiniteChronologicallyV10 R τ νi
      (fun k => by change τ (Iic (k : NNReal)) ≠ ⊤; rw [show τ (Iic (k : NNReal)) = ((k:NNReal):ENNReal) from nonnegativeLocalTimeLebesgueIicV10 _]; exact ENNReal.coe_ne_top)
      (fun w => (N w).restrict Ui) hsplit.2
    filter_upwards [hRep,hfinit] with w ⟨A,_,hp,hs,he⟩ hlocal
    have hK : (N w).restrict Ui = Measure.sum (fun a : ↑(A ∩ Ui) => Measure.dirac a.val) := by
      change (poissonRandomMeasure counts Y w).restrict Ui = _
      rw [he,restrictDiracSetSumEqualsIntersectedPointSetV9 _ _ hmI]
    exact ⟨A ∩ Ui,fun a ha => ⟨hp a ha.1,ha.2⟩,fun a ha b hb hab => hs a ha.1 b hb.1 hab,
      hlocal (A ∩ Ui) hK,hK⟩


/- From poisson_local_time_reference.v1.lean -/
private theorem localTimeLebesgueMassOfShiftedWindowV9 (s d : NNReal) :
    (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))) (Ioc s (s+d)) = (d : ENNReal) := by
  have hh : Real.toNNReal ⁻¹' Ioc s (s+d) ∩ Ici (0 : ℝ) = Ioc (s : ℝ) ((s:ℝ)+d) := by
    ext x
    change (s < x.toNNReal ∧ x.toNNReal ≤ s+d) ∧ 0 ≤ x ↔
      (s : ℝ) < x ∧ x ≤ (s:ℝ)+d
    rw [Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe,NNReal.coe_add]
    exact ⟨fun h => h.1,fun h => ⟨h, (NNReal.coe_nonneg s).trans h.1.le⟩⟩
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioc,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc),hh,Real.volume_Ioc]
  rw [add_sub_cancel_left,ENNReal.ofReal_coe_nnreal]


/- From killing_handoff.lean -/
private theorem atomicMeasureMeasurableCountEncardV10
    {E : Type} [MeasurableSpace E] (A S : Set E) (hS : MeasurableSet S)
    :
    (Measure.sum (fun a : A => Measure.dirac a.val)) S = ((A ∩ S).encard : ENNReal) := by
  classical
  rw [Measure.sum_apply _ hS]
  have hD (a : A) : Measure.dirac a.val S =
      {a : A | a.val ∈ S}.indicator (fun _ => (1 : ENNReal)) a := by
    rw [Measure.dirac_apply' _ hS]
    by_cases hk : a.val ∈ S <;> simp [hk]
  simp_rw [hD]
  rw [← tsum_subtype]
  let e : {a : A // a.val ∈ S} ≃ ↑(A ∩ S) := {
    toFun a := ⟨a.val.val,a.val.property,a.property⟩
    invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inv a := rfl
    right_inv a := rfl }
  calc
    (∑' (_ : {a : A // a.val ∈ S}), (1 : ENNReal)) =
        ∑' (_ : ↑(A ∩ S)), (1 : ENNReal) := e.tsum_eq (fun _ : ↑(A ∩ S) => (1 : ENNReal))
    _ = _ := ENNReal.tsum_set_one _

private theorem finiteAtomicCountsAndHitsOnHalfOpenRectanglesV9
    {E : Type} [MeasurableSpace E] (S : Set (NNReal × E)) (M : Measure (NNReal × E))
    (hp : ∀ a ∈ S, 0 < a.1) (hf : ∀ t, {a ∈ S | a.1 ≤ t}.Finite)
    (hM : M = Measure.sum (fun a : S => Measure.dirac a.val)) :
    (∀ s t (B : Set E), MeasurableSet B →
      M (Ioc s t ×ˢ B) = ((S ∩ (Ioc s t ×ˢ B)).ncard : ENNReal)) ∧
    (∀ t (B : Set E), MeasurableSet B →
      (M (Ioc 0 t ×ˢ B) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B)) := by
  classical
  have ff (s t) (B : Set E) : (S ∩ (Ioc s t ×ˢ B)).Finite :=
    (hf t).subset (fun a ha => ⟨ha.1,ha.2.1.2⟩)
  have h (s t) (B : Set E) (hB : MeasurableSet B) :
      M (Ioc s t ×ˢ B) = ((S ∩ (Ioc s t ×ˢ B)).ncard : ENNReal) := by
    rw [hM,atomicMeasureMeasurableCountEncardV10 S _ (measurableSet_Ioc.prod hB),← (ff s t B).cast_ncard_eq]
    rfl
  refine ⟨h,?_⟩
  intro t B hB
  rw [h _ _ _ hB,Nat.cast_ne_zero,Nat.pos_iff_ne_zero.symm,Set.ncard_pos (ff _ _ _)]
  exact ⟨fun ⟨a,ha,⟨_,ht⟩,hb⟩ => ⟨a,ha,ht,hb⟩,fun ⟨a,ha,ht,hb⟩ => ⟨a,ha,⟨hp a ha,ht⟩,hb⟩⟩

private theorem completeLethalRacesForSelectedAtomV9
    (S : Set (NNReal × ExcursionMarkV2)) (M : Measure (NNReal × ExcursionMarkV2))
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I) (hs : ∀ a ∈ S, a.2 ∈ I)
    (hf : ∀ t, {a ∈ S | a.1 ≤ t}.Finite)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (hh : ∀ t : NNReal, ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      (M (Ioc 0 t ×ˢ B) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B))
    (F : Option (NNReal × ExcursionMarkV2)) (he : F = none ↔ S = ∅)
    (hm : ∀ a, F = some a → a ∈ S ∧ ∀ b ∈ S, a.1 ≤ b.1)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    let L := F.elim (⊤:WithTop NNReal) (fun a => (a.1 : WithTop NNReal))
    let J := F.map Prod.snd
    (∀ t : NNReal, (t:WithTop NNReal) < L ↔ M (Ioc 0 t ×ˢ I) = 0) ∧
    (J = none ↔ L = ⊤) ∧
    (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J ∈ Option.some '' B ↔ ∃ k,
      M (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ M (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0)) := by
  classical
  dsimp only
  have hB (t : NNReal) (B : Set ExcursionMarkV2) (mb : MeasurableSet B) :
      M (Ioc 0 t ×ˢ (I ∩ B)) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B := by
    rw [hh t _ (hI.inter mb)]
    exact ⟨fun ⟨a,ha,ht,_,hb⟩ => ⟨a,ha,ht,hb⟩,fun ⟨a,ha,ht,hb⟩ => ⟨a,ha,ht,hs a ha,hb⟩⟩
  have hZ (t : NNReal) : M (Ioc 0 t ×ˢ I) = 0 ↔ ¬∃ a ∈ S, a.1 ≤ t := by
    have H := not_congr (hh t I hI)
    simp only [not_ne_iff] at H
    rw [H]
    exact not_congr ⟨fun ⟨a,ha,ht,_⟩ => ⟨a,ha,ht⟩,fun ⟨a,ha,ht⟩ => ⟨a,ha,ht,hs a ha⟩⟩
  have hBZ (t : NNReal) (B : Set ExcursionMarkV2) (mb : MeasurableSet B) :
      M (Ioc 0 t ×ˢ (I ∩ Bᶜ)) = 0 ↔ ¬∃ a ∈ S, a.1 ≤ t ∧ a.2 ∉ B := by
    simpa only [not_ne_iff,mem_compl_iff] using not_congr (hB t Bᶜ mb.compl)
  cases F with
  | none =>
    have emp := he.mp rfl
    refine ⟨fun t => ?_,iff_of_true rfl rfl,fun B mb => ?_⟩
    · rw [hZ]
      simp [emp]
      exact WithTop.coe_lt_top _
    · simp [hB _ _ mb,emp]
  | some a =>
    obtain ⟨ha,hmn⟩ := hm a rfl
    refine ⟨fun t => ?_,iff_of_false (by simp) WithTop.coe_ne_top,fun B mb => ?_⟩
    · change (t:WithTop NNReal) < (a.1:WithTop NNReal) ↔ _
      rw [WithTop.coe_lt_coe,hZ]
      exact ⟨fun h ⟨b,hb,hbt⟩ => (not_le_of_gt h) ((hmn b hb).trans hbt),
        fun h => lt_of_not_ge fun h' => h ⟨a,ha,h'⟩⟩
    · have eb : Option.some a.2 ∈ Option.some '' B ↔ a.2 ∈ B := by simp
      change Option.some a.2 ∈ _ ↔ _
      simpa only [eb,hB _ _ mb,hBZ _ _ mb] using
        firstLocallyFiniteMarkDetectedByCountableRacesV9 S hf hi a ha hmn v hv B

private theorem coupledLethalFirstOccurrenceV9
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (term : Ω → Option ExcursionMarkV2)
    (hTerm : Measurable term)
    (q : ℝ) (hq : 0 ≤ q) (hZero : q = 0 → ∀ᵐ w ∂P, term w = none)
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (ν : Measure ExcursionMarkV2) [IsFiniteMeasure ν]
    (hMass : ν univ = ENNReal.ofReal q)
    (hν : ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B})
    (τ : Measure NNReal) [SFinite τ] (hτ : ∀ s t : NNReal, s ≤ t → τ (Ioc s t) = (↑(t-s):ENNReal))
    (R : Measure W) [IsProbabilityMeasure R] (N : W → Measure (NNReal × ExcursionMarkV2))
    (hN : Measurable N) (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod ν) N)
    (hAtoms : ∀ᵐ w ∂ R, ∃ A : Set (NNReal × ExcursionMarkV2),
      (∀ a ∈ A, 0 < a.1 ∧ a.2 ∈ I) ∧ (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      (∀ t : NNReal, {a ∈ A | a.1 ≤ t}.Finite) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val))
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    ∃ (L : W → WithTop NNReal) (J : W → Option ExcursionMarkV2), Measurable L ∧ Measurable J ∧
      (∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < L w ↔ N w (Ioc 0 t ×ˢ I) = 0) ∧
        (J w = none ↔ L w = ⊤) ∧
        (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
          N w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ N w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0))) ∧
      (∀ (t : NNReal) (C : Set (Option ExcursionMarkV2)), MeasurableSet C →
        ∃ H : Set (Measure (NNReal × ExcursionMarkV2)), MeasurableSet H ∧
          {w | (t:WithTop NNReal) < L w ∧ J w ∈ C} =ᵐ[R] N ⁻¹' H) ∧
      (∀ (t : NNReal) (C : Set (Option ExcursionMarkV2)), MeasurableSet C →
        R {w | (t : WithTop NNReal) < L w ∧ J w ∈ C} =
          ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * P {w | term w ∈ C}) := by
  classical
  obtain ⟨M,S,hM,heq,hs⟩ := normalizeLethalAtomicRepresentationOffMeasurableNullSetV9 R N hN I hAtoms
  have cnt (w : W) := finiteAtomicCountsAndHitsOnHalfOpenRectanglesV9 (S w) (M w)
    (fun a ha => ((hs w).1 a ha).1) (hs w).2.2.1 (hs w).2.2.2
  have hit (t : NNReal) (B : Set ExcursionMarkV2) (hB : MeasurableSet B) :
      MeasurableSet {w | ∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ B} := by
    have e : {w | ∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ B} = {w | M w (Ioc 0 t ×ˢ B) = 0}ᶜ := by
      ext w
      exact ((cnt w).2 t B hB).symm
    rw [e]
    exact (((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hM) (measurableSet_singleton _)).compl
  obtain ⟨F,fe,fm,hT,hJ⟩ := measurableFirstAtomOfFiniteLethalPointRepresentationV9 S
    (fun w => (hs w).2.2.1) (fun w => (hs w).2.1) hit v hv
  let T (w : W) : WithTop NNReal := match F w with | none => ⊤ | some a => a.1
  let J (w : W) := (F w).map Prod.snd
  have hmT : Measurable T := hT
  have hmJ : Measurable J := hJ
  have cert (w : W) :=
    completeLethalRacesForSelectedAtomV9 (S w) (M w) I hI (fun a h => ((hs w).1 a h).2)
      (hs w).2.2.1 (hs w).2.1 (cnt w).2 (F w) (fe w) (fm w) v hv
  have Te (w : W) : (F w).elim (⊤:WithTop NNReal) (fun a => (a.1:WithTop NNReal)) = T w := by
    cases H : F w <;> unfold T <;> rw [H] <;> rfl
  have hw : ∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < T w ↔ N w (Ioc 0 t ×ˢ I) = 0) ∧
      (J w = none ↔ T w = ⊤) ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
          N w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ N w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0)) := by
    filter_upwards [heq] with w ew
    rw [←ew,←Te w]
    exact cert w
  refine ⟨T,J,hmT,hmJ,hw,firstLethalTailMarkEventFactorsThroughRestrictedMeasureV9 R N T J I hI v
    (hw.mono (fun w h => ⟨h.1,h.2.2⟩)),?_⟩
  let C (w : W) (t : NNReal) (B : Set ExcursionMarkV2) := {a ∈ S w | a.1 ≤ t ∧ a.2 ∈ B}.ncard
  have hC : IsMarkedPoissonPointProcess R ν C := by
    apply finiteAtomicRectangleCountsAreMarkedPoissonV9 R ν M S hM
      (fun w a ha => ((hs w).1 a ha).1) (fun w => (hs w).2.2.1) (fun w => (cnt w).1)
    intro k a b B c hB hd
    have h := finiteLethalTimeMarkPoissonRectangleLawV9 R ν τ hτ N hPRM k a b B c hB hd
    apply Eq.trans _ h
    apply measure_congr
    filter_upwards [heq] with w ew
    exact congrArg (fun μ : Measure (NNReal × ExcursionMarkV2) => ∀ i, μ (Ioc (a i) (b i) ×ˢ B i) = (c i : ENNReal)) ew
  have fs (w : W) := locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9 (S w) (F w)
    (fun a ha => ((hs w).1 a ha).1) (hs w).2.2.1 (fe w) (fm w)
  have hσ (w : W) : T w = sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | 0 < t ∧ 0 < C w t univ}) := by
    have g (x : Option (NNReal × ExcursionMarkV2)) (h0 : x = none ↔ S w = ∅)
        (h1 : ∀ a, x = some a → a ∈ S w ∧ ∀ b ∈ S w, a.1 ≤ b.1) :
        x.elim (⊤:WithTop NNReal) (fun a => (a.1:WithTop NNReal)) =
          sInf ((fun t : NNReal => (t:WithTop NNReal)) '' {t | 0 < t ∧ 0 < C w t univ}) := by
      cases x with
      | none => exact (locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9 (S w) none
          (fun a ha => ((hs w).1 a ha).1) (hs w).2.2.1 h0 h1).1.symm
      | some a => exact (locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9 (S w) (some a)
          (fun a ha => ((hs w).1 a ha).1) (hs w).2.2.1 h0 h1).1.symm
    exact (Te w).symm.trans (g (F w) (fe w) (fm w))
  have hfirst : ∀ᵐ w ∂ R, (T w = ⊤ → J w = none) ∧
      (T w ≠ ⊤ → ∃ e : ExcursionMarkV2, J w = some e ∧ 0 < C w ((T w).untopD 0) {e}) := by
    exact Eventually.of_forall fun w => by
      rw [hσ w]
      refine ⟨(fs w).2.1,fun h => ?_⟩
      obtain ⟨e,he,_,hc⟩ := (fs w).2.2 h
      exact ⟨e,he,hc⟩
  by_cases hz : q = 0
  · have surv : SurvivalLaw R T 0 := by
      have hr : ∀ᵐ w ∂ R,
          let σ := sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | 0 < t ∧ 0 < C w t univ})
          (σ = ⊤ → J w = none) ∧ (σ ≠ ⊤ → ∃ x, J w = some x ∧ x ∈ (univ : Set ExcursionMarkV2) ∧
            0 < C w (σ.untopD 0) {x}) := by
        filter_upwards [hfirst] with w h
        dsimp only
        rw [← hσ w]
        simpa using h
      intro t
      have e := (markedPoissonFirstArrivalSurvivalAndRestriction R ν C univ J hC
        MeasurableSet.univ (measure_lt_top _ _) hr).1 t
      have e' : (fun w => sInf ((fun u : NNReal => (u:WithTop NNReal)) '' {u | 0 < u ∧ 0 < C w u univ})) = T :=
        funext fun w => (hσ w).symm
      change R {w | (t:WithTop NNReal) < (fun w => sInf ((fun u : NNReal => (u:WithTop NNReal)) ''
        {u | 0 < u ∧ 0 < C w u univ})) w} = _ at e
      rw [e'] at e
      simpa only [hMass,hz,ENNReal.ofReal_zero,ENNReal.toReal_zero,zero_mul,neg_zero] using e
    have ht0 := zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9 R T J hmT surv
      (hw.mono (fun w h => h.2.1.mpr))
    intro t B hB
    have er : {w | (t:WithTop NNReal) < T w ∧ J w ∈ B} =ᵐ[R] {w : W | (none:Option ExcursionMarkV2) ∈ B} := by
      filter_upwards [ht0] with w h
      apply propext
      change (_ ∧ _) ↔ _
      rw [h.1,h.2]
      exact and_iff_right (WithTop.coe_lt_top t)
    have ep : {w | term w ∈ B} =ᵐ[P] {w : Ω | (none:Option ExcursionMarkV2) ∈ B} := by
      filter_upwards [hZero hz] with w h
      exact congrArg (fun x : Option ExcursionMarkV2 => x ∈ B) h
    rw [measure_congr er,measure_congr ep,hz]
    by_cases h : (none : Option ExcursionMarkV2) ∈ B <;> simp [h]
  · have pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have masspos : 0 < ν univ := by rw [hMass]; exact ENNReal.ofReal_pos.mpr pos
    apply positiveKillingFirstPointMatchesEveryTerminalMarkTestV9 P R term J T hTerm hmJ q pos ν hMass hν
    intro t B hB
    have hr := finiteRateLethalFirstPointTailMarkFactorisationV9 R ν C T J hC hσ hfirst masspos t B hB
    simpa only [hMass,ENNReal.toReal_ofReal hq] using hr

private theorem positiveKillingTimeBoundsEveryRepresentedLethalPointV9
    {W : Type} [MeasurableSpace W] (R : Measure W) [IsProbabilityMeasure R]
    (N : W → Measure (NNReal × ExcursionMarkV2)) (T : W → WithTop NNReal)
    (hT : Measurable T) (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
       ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l)
    (hz : R {w | ((0:NNReal):WithTop NNReal) < T w} = 1)
    (hc : ∀ᵐ w ∂ R, ∀ k, (v k : WithTop NNReal) < T w → N w (Ioc 0 (v k) ×ˢ I) = 0) :
    ∀ᵐ w ∂ R, ((0:NNReal):WithTop NNReal) < T w ∧ ∀ A : Set (NNReal × ExcursionMarkV2),
      (∀ a ∈ A, 0 < a.1) → N w = Measure.sum (fun a : A => Measure.dirac a.val) →
        ∀ a ∈ A, a.2 ∈ I → T w ≤ (a.1 : WithTop NNReal) := by
  have hpos : ∀ᵐ w ∂ R, ((0:NNReal):WithTop NNReal) < T w :=
    (mem_ae_iff_prob_eq_one (hT measurableSet_Ioi)).mpr hz
  filter_upwards [hc,hpos] with w hw h0
  refine ⟨h0,fun A hp hN a ha haI => ?_⟩
  by_contra! h
  obtain ⟨k,hak,hkT⟩ := hv a.1 (T w) h
  have rz := hw k hkT
  have hU : MeasurableSet (Ioc 0 (v k) ×ˢ I) := measurableSet_Ioc.prod hI
  rw [hN,Measure.sum_apply _ hU,ENNReal.tsum_eq_zero] at rz
  have e := rz (⟨a,ha⟩ : A)
  have hm : a ∈ Ioc 0 (v k) ×ˢ I := ⟨⟨hp a ha,hak⟩,haI⟩
  rw [Measure.dirac_apply' _ hU, Set.indicator_of_mem hm] at e
  exact one_ne_zero e

private theorem pushforwardKillingGeometryForEveryChosenSimpleRepresentationV9
    {W : Type} [MeasurableSpace W] (R : Measure W) [IsProbabilityMeasure R]
    (N K : W → Measure (NNReal × ExcursionMarkV2)) (L : W → WithTop NNReal)
    (J : W → Option ExcursionMarkV2) (C : W → Measure (NNReal × ExcursionMarkV2))
    (hN : Measurable N) (hL : Measurable L) (hJ : Measurable J) (hC : Measurable C)
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (hK : ∀ w, K w = (N w).restrict (Prod.snd ⁻¹' I))
    (hFinite : ∀ n : Nat, ∀ᵐ w ∂ R, K w (Ioc 0 (n:NNReal) ×ˢ I) ≠ ⊤)
    (D : Nat → Set ExcursionMarkV2) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ a b : ExcursionMarkV2, (∀ j, a ∈ D j ↔ b ∈ D j) → a = b)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l)
    (hRace : ∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < L w ↔ K w (Ioc 0 t ×ˢ I) = 0) ∧
      (J w = none ↔ L w = ⊤) ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
        K w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ K w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0))) :
    let Q := Measure.map (fun w => (N w,L w,J w,C w)) R
    ∀ᵐ z ∂Q, ∀ A : Set (NNReal × ExcursionMarkV2), (∀ a ∈ A, 0 < a.1) →
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) → z.1 = Measure.sum (fun a : A => Measure.dirac a.val) →
      if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, a.2 ∉ I
      else ∃ m : ExcursionMarkV2, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧ m ∈ I ∧
        ∀ a ∈ A, a.2 ∈ I → z.2.1 ≤ (a.1 : WithTop NNReal) := by
  classical
  let X := NNReal × ExcursionMarkV2
  let St := Measure X × WithTop NNReal × Option ExcursionMarkV2 × Measure X
  let F (w : W) : St := (N w,L w,J w,C w)
  let Q := Measure.map F R
  have hF : Measurable F := hN.prodMk (hL.prodMk (hJ.prodMk hC))
  have eqv (w : W) (t : NNReal) (B : Set ExcursionMarkV2) (mb : MeasurableSet B) (sub : B ⊆ I) :
      K w (Ioc 0 t ×ˢ B) = N w (Ioc 0 t ×ˢ B) := by
    rw [hK w,Measure.restrict_apply (measurableSet_Ioc.prod mb),inter_eq_left.mpr]
    exact fun a ha => sub ha.2
  let Good (n : Measure X) (l : WithTop NNReal) (j : Option ExcursionMarkV2) :=
      (∀ k, (v k : WithTop NNReal) < l ↔ n (Ioc 0 (v k) ×ˢ I) = 0) ∧ (j = none ↔ l = ⊤) ∧
      (∀ u, j ∈ Option.some '' D u ↔ ∃ k, n (Ioc 0 (v k) ×ˢ (I ∩ D u)) ≠ 0 ∧
          n (Ioc 0 (v k) ×ˢ (I ∩ (D u)ᶜ)) = 0)
  have hMeas : MeasurableSet {z : St | Good z.1 z.2.1 z.2.2.1} := by
    have m : Measurable (fun z : St => (z.1,z.2.1,z.2.2.1)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    exact m (measurableFirstLethalAtomGraphFromRationalRacesV9 I hI D hD hSep v hv).1
  have hQ : ∀ᵐ z ∂Q, Good z.1 z.2.1 z.2.2.1 := by
    apply (ae_map_iff hF.aemeasurable hMeas).2
    filter_upwards [hRace] with w hw
    refine ⟨fun k => ?_,hw.2.1,fun u => ?_⟩
    · simpa only [F,eqv w _ I hI Subset.rfl] using hw.1 (v k)
    · simpa only [F,eqv w _ _ (hI.inter (hD u)) inter_subset_left,
        eqv w _ _ (hI.inter (hD u).compl) inter_subset_left] using hw.2.2 (D u) (hD u)
  have fQ (n : Nat) : ∀ᵐ z ∂Q, z.1 (Ioc 0 (n:NNReal) ×ˢ I) ≠ ⊤ := by
    have m : MeasurableSet {z : St | z.1 (Ioc 0 (n:NNReal) ×ˢ I) = ⊤} :=
      ((Measure.measurable_coe (measurableSet_Ioc.prod hI)).comp measurable_fst) (measurableSet_singleton _)
    apply (ae_map_iff hF.aemeasurable m.compl).2
    filter_upwards [hFinite n] with w hw
    simpa only [F,eqv w _ I hI Subset.rfl] using hw
  filter_upwards [hQ,ae_all_iff.mpr fQ] with z hg hfin
  intro A hp hi he
  have fA (t : NNReal) : {a ∈ A | a.2 ∈ I ∧ a.1 ≤ t}.Finite := by
    obtain ⟨n,hn⟩ := exists_nat_ge t
    let U := Ioc 0 (n:NNReal) ×ˢ I
    have hU : MeasurableSet U := measurableSet_Ioc.prod hI
    have ff : (A ∩ U).Finite := by
      by_contra hf
      have e := atomicMeasureMeasurableCountEncardV10 A U hU
      rw [←he,Set.encard_eq_top hf,ENat.toENNReal_top] at e
      exact hfin n e
    exact ff.subset fun a ha => ⟨ha.1,⟨hp a ha.1,ha.2.2.trans hn⟩,ha.2.1⟩
  exact markedKillingGraphIdentifiesFirstInfiniteExcursionV9 I hI D hD hSep v hv z.1 A hp hi fA he
    z.2.1 z.2.2.1 hg.1 hg.2.1 hg.2.2

private theorem finiteLethalIntensityHasFiniteBoundedHorizonEvaluationsV9
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] (R : Measure Ω) [IsProbabilityMeasure R]
    (τ : Measure NNReal) [SFinite τ] (hτ : ∀ s t : NNReal, s ≤ t → τ (Ioc s t) = (↑(t-s) : ENNReal))
    (ν : Measure E) [IsFiniteMeasure ν] (K : Ω → Measure (NNReal × E))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod ν) K)
    (I : Set E) (hI : MeasurableSet I) :
    ∀ n : Nat, ∀ᵐ w ∂ R, K w (Ioc 0 (n:NNReal) ×ˢ I) ≠ ⊤ := by
  intro n
  have hf : τ.prod ν (Ioc 0 (n:NNReal) ×ˢ I) < ⊤ := by
    rw [Measure.prod_prod,hτ _ _ zero_le]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  filter_upwards [hN.1.2.1 _ (measurableSet_Ioc.prod hI) hf] with w hw
  obtain ⟨k,hk⟩ := hw
  rw [hk]
  exact ENNReal.natCast_ne_top k


/- From stopped_reference_prefix_equals_finite.v4.lean -/
private theorem stoppedReferencePrefixEqualsFiniteMarkRestrictionV9
    {M : Type} [MeasurableSpace M] (N : Measure (NNReal × M))
    (A : Set (NNReal × M))
    (hAtoms : N = Measure.sum (fun a : A => Measure.dirac a.val))
    (I : Set M) (hI : MeasurableSet I)
    (l : WithTop NNReal) (s : NNReal) (hs : (s : WithTop NNReal) < l)
    (hFirst : ∀ a ∈ A, a.2 ∈ I → l ≤ (a.1 : WithTop NNReal)) :
    let E := NNReal × M
    ((N.restrict {a : E | (a.1 : WithTop NNReal) < l}).restrict {a : E | a.1 ≤ s}) =
      ((N.restrict {a : E | a.2 ∉ I}).restrict {a : E | a.1 ≤ s}) := by
  let E := NNReal × M
  let H : Set E := {a | a.1 ≤ s}
  let L : Set E := {a | (a.1 : WithTop NNReal) < l}
  let Fin : Set E := {a | a.2 ∉ I}
  have hH : MeasurableSet H := measurableSet_le measurable_fst measurable_const
  have hFin : MeasurableSet Fin := measurable_snd hI.compl
  have hSub : H ⊆ L := fun a ha => (WithTop.coe_le_coe.mpr ha).trans_lt hs
  have hNull : N (H \ Fin) = 0 := by
    have hm : MeasurableSet (H \ Fin) := hH.diff hFin
    rw [hAtoms,Measure.sum_apply _ hm]
    have he (a : A) : Measure.dirac a.val (H \ Fin) = 0 := by
      rw [Measure.dirac_apply' _ hm,Set.indicator_of_notMem]
      intro ha
      have hI : a.val.2 ∈ I := by simpa only [Fin,Set.mem_ofPred_eq,not_not] using ha.2
      exact (not_lt_of_ge (hFirst a.val a.property hI)) (hSub ha.1)
    simp_rw [he,tsum_zero]
  change (N.restrict L).restrict H = (N.restrict Fin).restrict H
  rw [Measure.restrict_restrict hH,Measure.restrict_restrict hH,Set.inter_eq_left.mpr hSub]
  apply Measure.restrict_congr_set
  apply Filter.EventuallyEq.symm
  have hGood : ∀ᵐ a ∂N, a ∉ H \ Fin := by
    apply ae_iff.mpr
    convert hNull using 1
    congr 1
    ext a
    simp
  filter_upwards [hGood] with a ha
  show (a ∈ H ∧ a ∈ Fin) = (a ∈ H)
  apply propext
  exact ⟨And.left,fun h => ⟨h,by by_contra h'; exact ha ⟨h,h'⟩⟩⟩


/- From stopped_reference_rectangle_from_indep.v1.lean -/
private theorem killedReferenceTailRectanglesFromIndependentRestrictionsV9
    {Ω E J : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Nf Nk : Ω → Measure (NNReal × E))
    (hf : Measurable Nf) (hk : Measurable Nk)
    (hInd : Measure.map (fun w => (Nf w,Nk w)) P =
      (Measure.map Nf P).prod (Measure.map Nk P))
    (L : Ω → WithTop NNReal) (mark : Ω → J)
    (config : Ω → Measure (NNReal × E))
    (hPrior : ∀ s : NNReal, ∀ᵐ w ∂P, (s : WithTop NNReal) < L w →
      (config w).restrict {a | a.1 ≤ s} = (Nf w).restrict {a | a.1 ≤ s})
    (hTrace : ∀ (t : NNReal) (C : Set J), MeasurableSet C →
      ∃ B : Set (Measure (NNReal × E)), MeasurableSet B ∧
        ∀ᵐ w ∂P, Nk w ∈ B ↔ ((t : WithTop NNReal) < L w ∧ mark w ∈ C))
    (s t : NNReal) (hst : s ≤ t)
    (A : Set (Measure (NNReal × E))) (hA : MeasurableSet A)
    (C : Set J) (hC : MeasurableSet C) :
    P {w | (t : WithTop NNReal) < L w ∧
      (config w).restrict {a | a.1 ≤ s} ∈ A ∧ mark w ∈ C} =
      P {w | (Nf w).restrict {a | a.1 ≤ s} ∈ A} *
      P {w | (t : WithTop NNReal) < L w ∧ mark w ∈ C} := by
  let E' := NNReal × E
  let R : Set E' := {a | a.1 ≤ s}
  let f : Measure E' → Measure E' := fun μ => μ.restrict R
  have hR : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  have hmap : Measurable f := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simpa only [f,Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hR)
  obtain ⟨B,hB,hEq⟩ := hTrace t C hC
  let D := f ⁻¹' A
  have hD : MeasurableSet D := hmap hA
  letI : IsProbabilityMeasure (Measure.map Nk P) := Measure.isProbabilityMeasure_map hk.aemeasurable
  have h := congrArg (fun μ : Measure (Measure E' × Measure E') => μ (D ×ˢ B)) hInd
  change (Measure.map (fun w => (Nf w,Nk w)) P) (D ×ˢ B) =
    ((Measure.map Nf P).prod (Measure.map Nk P)) (D ×ˢ B) at h
  rw [Measure.map_apply (hf.prodMk hk) (hD.prod hB),Measure.prod_prod,
    Measure.map_apply hf hD,Measure.map_apply hk hB] at h
  have hL : P ((fun w => (Nf w,Nk w)) ⁻¹' (D ×ˢ B)) =
      P {w | (t : WithTop NNReal) < L w ∧ (config w).restrict R ∈ A ∧ mark w ∈ C} := by
    apply measure_congr
    filter_upwards [hEq,hPrior s] with w he hPrior
    apply propext
    change ((Nf w).restrict R ∈ A ∧ Nk w ∈ B) ↔
      ((t : WithTop NNReal) < L w ∧ (config w).restrict R ∈ A ∧ mark w ∈ C)
    rw [he]
    constructor
    · rintro ⟨hA,hL,hC⟩
      rw [← hPrior ((WithTop.coe_le_coe.mpr hst).trans_lt hL)] at hA
      exact ⟨hL,hA,hC⟩
    · rintro ⟨hL,hA,hC⟩
      rw [hPrior ((WithTop.coe_le_coe.mpr hst).trans_lt hL)] at hA
      exact ⟨hA,hL,hC⟩
  have hRight : P (Nk ⁻¹' B) = P {w | (t : WithTop NNReal) < L w ∧ mark w ∈ C} := by
    apply measure_congr
    filter_upwards [hEq] with w hw
    exact propext hw
  rw [hL,hRight] at h
  exact h


/- From atomic_clock_support.v2.lean -/
private theorem atomicMeasureSupportedBelowClockV9 {E : Type} [MeasurableSpace E]
    (N : Measure (NNReal × E)) (A : Set (NNReal × E)) (L : WithTop NNReal)
    (h : N = Measure.sum (fun a : A => Measure.dirac a.val))
    (hs : ∀ a ∈ A, (a.1 : WithTop NNReal) < L) :
    N.restrict {a | (a.1 : WithTop NNReal) < L} = N := by
  classical
  let H : Set (NNReal × E) := {a | (a.1 : WithTop NNReal) < L}
  have hH : MeasurableSet H := measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) measurable_const
  ext B hB
  rw [Measure.restrict_apply hB,h,Measure.sum_apply _ (hB.inter hH),Measure.sum_apply _ hB]
  congr 1
  ext a
  rw [Measure.dirac_apply' _ (hB.inter hH),Measure.dirac_apply' _ hB]
  by_cases ha : a.val ∈ B <;> simp [ha,show a.val ∈ H from hs a.val a.property]


/- From reference_pushforward_geometry.inline.lean -/
private theorem measurableFiniteCutoffsExhaustLifetimeV9
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l) :
    ∃ r : Nat → WithTop NNReal → NNReal,
      (∀ n, Measurable (r n)) ∧ (∀ n, (Set.range (r n)).Finite) ∧
      (∀ l, Monotone (fun n => r n l)) ∧
      (∀ n l, 0 < l → (r n l : WithTop NNReal) < l) ∧
      (∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l → ∃ n, a ≤ r n l) := by
  let r : Nat → WithTop NNReal → NNReal := fun n l =>
    (Finset.range n).sup (fun i => if (v i : WithTop NNReal) < l then v i else 0)
  have hrs (n : Nat) (l : WithTop NNReal) : r (n+1) l =
      max (r n l) (if (v n : WithTop NNReal) < l then v n else 0) := by
    rw [show r (n+1) l = (Finset.range (n+1)).sup
      (fun i => if (v i : WithTop NNReal) < l then v i else 0) from rfl,
      Finset.range_add_one,Finset.sup_insert,sup_comm]
  have hm (n : Nat) : Measurable (r n) := by
    induction n with
    | zero => change Measurable (fun _ : WithTop NNReal => (0 : NNReal)); exact measurable_const
    | succ n ih =>
      have he : r (n+1) = fun l => max (r n l) (if (v n : WithTop NNReal) < l then v n else 0) :=
        funext (hrs n)
      rw [he]
      exact ih.max (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  have hr (n : Nat) : (Set.range (r n)).Finite := by
    induction n with
    | zero => change (Set.range (fun _ : WithTop NNReal => (0 : NNReal))).Finite; exact Set.finite_range_const
    | succ n ih =>
      apply (ih.union (Set.finite_singleton (v n))).subset
      rintro _ ⟨l,rfl⟩
      rw [hrs]
      by_cases hl : (v n : WithTop NNReal) < l
      · rw [if_pos hl]
        rcases le_total (r n l) (v n) with hn|hn
        · exact Or.inr (max_eq_right hn)
        · exact Or.inl ⟨l,(max_eq_left hn).symm⟩
      · rw [if_neg hl,max_eq_left (show 0 ≤ r n l from bot_le)]
        exact Or.inl ⟨l,rfl⟩
  have hmono (l : WithTop NNReal) : Monotone (fun n => r n l) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hrs]
    exact le_max_left _ _
  have hBelow (n : Nat) (l : WithTop NNReal) (hl : 0 < l) : (r n l : WithTop NNReal) < l := by
    induction n with
    | zero => exact hl
    | succ n ih =>
      rw [hrs]
      by_cases hv : (v n : WithTop NNReal) < l
      · rw [if_pos hv]
        rcases le_total (r n l) (v n) with hn|hn
        · rwa [max_eq_right hn]
        · rwa [max_eq_left hn]
      · rw [if_neg hv,max_eq_left (show 0 ≤ r n l from bot_le)]
        exact ih
  refine ⟨r,hm,hr,hmono,hBelow,?_⟩
  intro a l ha
  obtain ⟨k,hk,hl⟩ := hDense a l ha
  refine ⟨k+1,hk.trans ?_⟩
  rw [hrs,if_pos hl]
  exact le_max_right _ _

private theorem restrictMeasureBelowClockMeasurableV9
    {E : Type} [MeasurableSpace E]
    (clock : E → NNReal) (hClock : Measurable clock)
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l) :
    Measurable (fun z : Measure E × WithTop NNReal =>
      z.1.restrict {a | (clock a : WithTop NNReal) < z.2}) := by
  classical
  obtain ⟨r,hr,hFin,hMono,hBelow,hExh⟩ := measurableFiniteCutoffsExhaustLifetimeV9 v hDense
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let I (t : NNReal) : Set E := {a | clock a ≤ t}
  have hI (t : NNReal) : MeasurableSet (I t) := measurableSet_le hClock measurable_const
  let approx (n : Nat) (z : Measure E × WithTop NNReal) := z.1 (A ∩ I (r n z.2))
  have hm (n : Nat) : Measurable (approx n) := by
    intro B hB
    let T := Set.range (r n)
    letI : Fintype T := (hFin n).fintype
    have he : approx n ⁻¹' B =
        ⋃ t : T, ({z : Measure E × WithTop NNReal | r n z.2 = t.val} ∩
          ((fun z : Measure E × WithTop NNReal => z.1 (A ∩ I t.val)) ⁻¹' B)) := by
      ext z
      constructor
      · intro hz
        exact Set.mem_iUnion.mpr ⟨⟨r n z.2,Set.mem_range_self _⟩,rfl,hz⟩
      · intro hz
        obtain ⟨t,he,h⟩ := Set.mem_iUnion.mp hz
        change r n z.2 = t.val at he
        change z.1 (A ∩ I (r n z.2)) ∈ B
        rwa [he]
    rw [he]
    exact MeasurableSet.iUnion (fun t =>
      (measurableSet_eq_fun ((hr n).comp measurable_snd) measurable_const).inter
        (((Measure.measurable_coe (hA.inter (hI t.val))).comp measurable_fst) hB))
  let val (z : Measure E × WithTop NNReal) : ENNReal :=
    if 0 < z.2 then ⨆ n, approx n z else 0
  have hv : Measurable val := Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (Measurable.iSup hm) measurable_const
  convert hv using 1
  funext z
  rw [Measure.restrict_apply hA]
  by_cases hz : 0 < z.2
  · change z.1 (A ∩ {a | (clock a : WithTop NNReal) < z.2}) =
      if 0 < z.2 then ⨆ n, approx n z else 0
    rw [if_pos hz]
    have he : (⋃ n, A ∩ I (r n z.2)) = A ∩ {a | (clock a : WithTop NNReal) < z.2} := by
      ext a
      constructor
      · intro ha
        obtain ⟨n,ha,hn⟩ := Set.mem_iUnion.mp ha
        exact ⟨ha,(WithTop.coe_le_coe.mpr hn).trans_lt (hBelow n _ hz)⟩
      · rintro ⟨ha,hl⟩
        obtain ⟨n,hn⟩ := hExh (clock a) _ hl
        exact Set.mem_iUnion.mpr ⟨n,ha,hn⟩
    have hM : Monotone (fun n => A ∩ I (r n z.2)) :=
      fun i j hij a ha => ⟨ha.1,(show clock a ≤ r i z.2 from ha.2).trans (hMono _ hij)⟩
    rw [← he,hM.measure_iUnion]
  · change z.1 (A ∩ {a | (clock a : WithTop NNReal) < z.2}) =
      if 0 < z.2 then ⨆ n, approx n z else 0
    rw [if_neg hz]
    have he : {a | (clock a : WithTop NNReal) < z.2} = (∅ : Set E) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hz ((show (0 : WithTop NNReal) ≤ (clock a : WithTop NNReal) from bot_le).trans_lt ha)
    rw [he,Set.inter_empty,measure_empty]

private theorem stoppedRestrictionIdentityTransfersByAtomicTestsV9
    {Ω W E : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure Ω) (f : Ω → W) (hf : Measurable f)
    (clock : E → NNReal) (hClock : Measurable clock)
    (v : Nat → NNReal) (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l)
    (L : W → WithTop NNReal) (hL : Measurable L)
    (N C : W → Measure E) (hN : Measurable N) (hC : Measurable C)
    (D : Nat → Set E) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ x y : E, (∀ j, x ∈ D j ↔ y ∈ D j) → x = y)
    (S : Nat → Set E) (hS : ∀ j, MeasurableSet (S j))
    (hCover : ⋃ j, S j = Set.univ)
    (hSource : ∀ᵐ w ∂ P, C (f w) = (N (f w)).restrict {a | (clock a : WithTop NNReal) < L (f w)})
    (hFinite : ∀ᵐ z ∂(Measure.map f P), ∀ j, N z (S j) ≠ ⊤ ∧ C z (S j) ≠ ⊤)
    (hAtomic : ∀ᵐ z ∂(Measure.map f P), ∃ A A' : Set E,
      N z = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      C z = Measure.sum (fun a : A' => Measure.dirac a.val)) :
    ∀ᵐ z ∂(Measure.map f P), C z = (N z).restrict {a | (clock a : WithTop NNReal) < L z} := by
  let B (z : W) : Set E := {a | (clock a : WithTop NNReal) < L z}
  have hB (z : W) : MeasurableSet (B z) :=
    measurableSet_lt (WithTop.measurable_coe.comp hClock) measurable_const
  let T (z : W) := (N z).restrict (B z)
  have hT : Measurable T :=
    (restrictMeasureBelowClockMeasurableV9 clock hClock v hDense).comp (hN.prodMk hL)
  have hf' : ∀ᵐ z ∂(Measure.map f P), ∀ j, C z (S j) ≠ ⊤ ∧ T z (S j) ≠ ⊤ := by
    filter_upwards [hFinite] with z hz
    intro j
    refine ⟨(hz j).2,ne_top_of_le_ne_top (hz j).1 ?_⟩
    change (N z).restrict (B z) (S j) ≤ N z (S j)
    rw [Measure.restrict_apply (hS j)]
    exact measure_mono inter_subset_left
  have ha' : ∀ᵐ z ∂(Measure.map f P), ∃ A A' : Set E,
      C z = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      T z = Measure.sum (fun a : A' => Measure.dirac a.val) := by
    filter_upwards [hAtomic] with z ⟨A,A',hNz,hCz⟩
    refine ⟨A',A ∩ B z,hCz,?_⟩
    change (N z).restrict (B z) = _
    rw [hNz,restrictDiracSetSumEqualsIntersectedPointSetV9 _ _ (hB z)]
  exact atomicMeasureEqualityTransfersByCountableTestsV9 P f hf D hD hSep S hS hCover
    C T hC hT hSource hf' ha'

private theorem stoppedReferenceStateRetainsSimpleAtomsAndRestrictionV9
    {W E J : Type} [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace J]
    [MeasurableSpace.CountablySeparated E]
    (R : Measure W) (N : W → Measure E) (L : W → WithTop NNReal) (M : W → J)
    (hN : Measurable N) (hL : Measurable L) (hM : Measurable M)
    (clock : E → NNReal) (hClock : Measurable clock)
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l)
    (D : Nat → Set E) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ x y : E, (∀ j, x ∈ D j ↔ y ∈ D j) → x = y)
    (S : Nat → Set E) (hS : ∀ j, MeasurableSet (S j)) (hMono : Monotone S)
    (hCover : ⋃ j, S j = Set.univ)
    (hFinite : ∀ k, ∀ᵐ w ∂ R, N w (S k) ≠ ⊤)
    (hAtomic : ∀ᵐ w ∂ R, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < clock a) ∧
      (∀ a ∈ A, ∀ b ∈ A, clock a = clock b → a = b) ∧
      N w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    let C (w : W) := (N w).restrict {a | (clock a : WithTop NNReal) < L w}
    let f (w : W) := (N w,L w,M w,C w)
    ∀ᵐ z ∂ Measure.map f R, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < clock a) ∧
      (∀ a ∈ A, ∀ b ∈ A, clock a = clock b → a = b) ∧
      z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      z.2.2.2 = z.1.restrict {a | (clock a : WithTop NNReal) < z.2.1} := by
  dsimp only
  let B (l : WithTop NNReal) : Set E := {a | (clock a : WithTop NNReal) < l}
  have hB (l : WithTop NNReal) : MeasurableSet (B l) :=
    measurableSet_lt (WithTop.measurable_coe.comp hClock) measurable_const
  let C (w : W) := (N w).restrict (B (L w))
  have hC : Measurable C :=
    (restrictMeasureBelowClockMeasurableV9 clock hClock v hDense).comp (hN.prodMk hL)
  let State := Measure E × WithTop NNReal × J × Measure E
  let f (w : W) : State := (N w,L w,M w,C w)
  have hf : Measurable f := hN.prodMk (hL.prodMk (hM.prodMk hC))
  let Q := Measure.map f R
  let obsN (z : State) := z.1
  let obsC (z : State) := z.2.2.2
  let obsL (z : State) := z.2.1
  have hObsN : Measurable obsN := measurable_fst
  have hObsC : Measurable obsC := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hObsL : Measurable obsL := measurable_fst.comp measurable_snd
  have hFC (k : Nat) : ∀ᵐ w ∂ R, C w (S k) ≠ ⊤ := by
    filter_upwards [hFinite k] with w hw
    refine ne_top_of_le_ne_top hw ?_
    change (N w).restrict (B (L w)) (S k) ≤ N w (S k)
    rw [Measure.restrict_apply (hS k)]
    exact measure_mono inter_subset_left
  have hCAtoms : ∀ᵐ w ∂ R, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < clock a) ∧
      (∀ a ∈ A, ∀ b ∈ A, clock a = clock b → a = b) ∧
      C w = Measure.sum (fun a : A => Measure.dirac a.val) := by
    filter_upwards [hAtomic] with w ⟨A,hA,hp,hs,he⟩
    refine ⟨A ∩ B (L w),hA.mono inter_subset_left,fun a ha => hp a ha.1,fun a ha b hb hab =>
      hs a ha.1 b hb.1 hab,?_⟩
    change (N w).restrict (B (L w)) = _
    rw [he,restrictDiracSetSumEqualsIntersectedPointSetV9 _ _ (hB (L w))]
  have hAN := simpleLocallyFinitePointGeometryTransfersByLawV10 R Q N obsN hN hObsN S hS hMono hCover
    hFinite clock hClock hAtomic (by rw [Measure.map_map hObsN hf]; rfl)
  have hAC := simpleLocallyFinitePointGeometryTransfersByLawV10 R Q C obsC hC hObsC S hS hMono hCover
    hFC clock hClock hCAtoms (by rw [Measure.map_map hObsC hf]; rfl)
  have hFin' : ∀ᵐ z ∂ Q, ∀ k, obsN z (S k) ≠ ⊤ ∧ obsC z (S k) ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro k
    let U : Set State := {z | obsN z (S k) ≠ ⊤ ∧ obsC z (S k) ≠ ⊤}
    have hU : MeasurableSet U :=
      (((Measure.measurable_coe (hS k)).comp hObsN) (measurableSet_singleton ⊤)).compl.inter
      (((Measure.measurable_coe (hS k)).comp hObsC) (measurableSet_singleton ⊤)).compl
    change ∀ᵐ z ∂ Measure.map f R, z ∈ U
    apply (ae_map_iff hf.aemeasurable hU).2
    filter_upwards [hFinite k,hFC k] with w hn hc
    exact ⟨hn,hc⟩
  have hAC' : ∀ᵐ z ∂ Q, ∃ A A' : Set E,
      obsN z = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      obsC z = Measure.sum (fun a : A' => Measure.dirac a.val) := by
    filter_upwards [hAN,hAC] with z ⟨A,_,_,_,hA⟩ ⟨A',_,_,_,hA'⟩
    exact ⟨A,A',hA,hA'⟩
  have hEq := stoppedRestrictionIdentityTransfersByAtomicTestsV9 R f hf clock hClock v hDense
    obsL hObsL obsN obsC hObsN hObsC D hD hSep S hS hCover
    (Filter.Eventually.of_forall (fun _ => rfl)) hFin' hAC'
  filter_upwards [hAN,hEq] with z ⟨A,hA,hp,hs,he⟩ hR
  exact ⟨A,hA,hp,hs,he,hR⟩


/- From excursion_countably_separating.v2.lean -/
private theorem excursionMarksAndTimesCountableSeparatingTestsV9 :
    ∃ C : Nat → Set (NNReal × ExcursionMarkV2), (∀ i, MeasurableSet (C i)) ∧
      ∀ a b : NNReal × ExcursionMarkV2, (∀ i, a ∈ C i ↔ b ∈ C i) → a = b := by
  obtain ⟨D,hD,F,hF,hEval⟩ := markedClockCountableRightEvaluation
  letI : Countable D := hD.to_subtype
  have hPathMeas (t : NNReal) : Measurable (fun z : ExcursionMarkV2 => z.val.1 t) := by
    letI : MeasurableSpace (Option NNReal) := Kyprianou.Ch06.instMeasurableOptionExcursionV2
    exact (measurable_pi_apply t).comp (measurable_fst.comp measurable_subtype_coe)
  let obs (i : Option D) (z : NNReal × ExcursionMarkV2) : ℝ :=
    match i with
    | none => (z.1 : ℝ)
    | some t => z.2.val.1 t.val
  have hm (i : Option D) : Measurable (obs i) := by
    cases i
    · exact measurable_fst.coe_nnreal_real
    · exact (hPathMeas _).comp measurable_snd
  obtain ⟨u,hu⟩ := exists_surjective_nat (Option D × ℚ)
  let C (k : Nat) : Set (NNReal × ExcursionMarkV2) := {z | obs (u k).1 z ≤ ((u k).2 : ℝ)}
  refine ⟨C,fun i => measurableSet_le (hm _) measurable_const,?_⟩
  intro a b he
  have hObs (i : Option D) : obs i a = obs i b := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      obtain ⟨k,hk⟩ := hu (i,q)
      have hK := he k
      change (obs (u k).1 a ≤ ((u k).2 : ℝ)) ↔ obs (u k).1 b ≤ ((u k).2 : ℝ) at hK
      rw [hk] at hK
      exact hq'.not_ge (hK.mpr hq.le)
    · by_contra! h
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      obtain ⟨k,hk⟩ := hu (i,q)
      have hK := he k
      change (obs (u k).1 a ≤ ((u k).2 : ℝ)) ↔ obs (u k).1 b ≤ ((u k).2 : ℝ) at hK
      rw [hk] at hK
      exact hq'.not_ge (hK.mp hq.le)
  have ht : a.1 = b.1 := NNReal.eq (hObs none)
  have hp : a.2.val.1 = b.2.val.1 := by
    have hd : (fun t : D => a.2.val.1 t) = fun t : D => b.2.val.1 t := by
      funext t
      exact hObs (some t)
    funext t
    rw [← hEval (a.2.val.1) a.2.property.2.2.1 t,
      ← hEval (b.2.val.1) b.2.property.2.2.1 t,hd]
  have hlAux (x y : ExcursionMarkV2) (hpath : x.val.1 = y.val.1) :
      x.val.2.1 ≤ y.val.2.1 := by
    by_contra! h
    have hnt : y.val.2.1 ≠ ⊤ := ne_of_lt (h.trans_le le_top)
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hnt
    have hs0 : 0 < s := WithTop.coe_lt_coe.mp (hs ▸ y.property.1)
    have hneg : x.val.1 s < 0 := x.property.2.1 s hs0 (hs.symm ▸ h)
    have hnon := y.property.2.2.2.2.2
    rw [if_neg hnt] at hnon
    have hnon' : 0 ≤ y.val.1 s := by
      have he := hnon.1
      rw [← hs,WithTop.untopD_coe] at he
      exact he
    rw [hpath] at hneg
    exact hneg.not_ge hnon'
  have hl : a.2.val.2.1 = b.2.val.2.1 :=
    le_antisymm (hlAux a.2 b.2 hp) (hlAux b.2 a.2 hp.symm)
  have hDepth : a.2.val.2.2.1 = b.2.val.2.2.1 := by
    rw [a.2.property.2.2.2.2.1,b.2.property.2.2.2.2.1,hp,hl]
  have hEnd : a.2.val.2.2.2 = b.2.val.2.2.2 := by
    have ha := a.2.property.2.2.2.2.2
    have hb := b.2.property.2.2.2.2.2
    by_cases h : a.2.val.2.1 = ⊤
    · rw [if_pos h] at ha
      rw [if_pos (hl.symm.trans h)] at hb
      exact ha.trans hb.symm
    · rw [if_neg h] at ha
      rw [if_neg (hl ▸ h)] at hb
      have h' := ha.2.1
      have h'' := hb.2.1
      rw [hp,hl] at h'
      exact h'.trans h''.symm
  exact Prod.ext ht (Subtype.ext (Prod.ext hp (Prod.ext hl (Prod.ext hDepth hEnd))))


/- From stopped_excursion_match_reference_state.inline.lean -/
private theorem movingPrefixMeasurableV9
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E]
    (L : W → WithTop NNReal) (N : W → Measure (NNReal × E))
    (hL : Measurable L) (hN : Measurable N) (r : Nat → WithTop NNReal → NNReal)
    (hr : ∀ n, Measurable (r n)) (hFin : ∀ n, (Set.range (r n)).Finite) :
    ∀ n, Measurable (fun w => (N w).restrict {a | a.1 ≤ r n (L w)}) := by
  classical
  intro n
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let g : W → NNReal := r n ∘ L
  let T := Set.range (r n)
  letI : Fintype T := (hFin n).fintype
  have hg : Measurable g := (hr n).comp hL
  let F (z : T) (w : W) := N w (A ∩ {a | a.1 ≤ z.val})
  have hF (z : T) : Measurable (F z) :=
    (Measure.measurable_coe (hA.inter (measurableSet_le measurable_fst measurable_const))).comp hN
  simp_rw [Measure.restrict_apply hA]
  intro B hB
  have he : (fun w => N w (A ∩ {a | a.1 ≤ r n (L w)})) ⁻¹' B =
      ⋃ z : T, {w | g w = z.val} ∩ (F z ⁻¹' B) := by
    ext w
    constructor
    · intro hw
      exact Set.mem_iUnion.mpr ⟨⟨g w,Set.mem_range_self (L w)⟩,rfl,hw⟩
    · intro hw
      obtain ⟨z,hz,h⟩ := Set.mem_iUnion.mp hw
      change r n (L w) = z.val at hz
      change N w (A ∩ {a | a.1 ≤ r n (L w)}) ∈ B
      rwa [hz]
  rw [he]
  exact MeasurableSet.iUnion (fun z => (measurableSet_eq_fun hg measurable_const).inter (hF z hB))


private theorem movingPrefixMonotoneV9
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E]
    (L : W → WithTop NNReal) (N : W → Measure (NNReal × E))
    (r : Nat → WithTop NNReal → NNReal) (hMon : ∀ l, Monotone (fun n => r n l)) :
    ∀ w A, MeasurableSet A → Monotone (fun n => (N w).restrict {a | a.1 ≤ r n (L w)} A) := by
  classical
  let I (s : NNReal) : Set (NNReal × E) := {a | a.1 ≤ s}
  have hI (s : NNReal) : MeasurableSet (I s) := measurableSet_le measurable_fst measurable_const
  let E' := NNReal × E
  let cut {W : Type} (f : W → WithTop NNReal) (M : W → Measure E') (n : Nat) (w : W) :=
    (M w).restrict (I (r n (f w)))
  have hMonCut {W : Type} (f : W → WithTop NNReal) (M : W → Measure E') (w : W)
      (A : Set E') (hA : MeasurableSet A) : Monotone (fun n => cut f M n w A) := by
    intro i j hij
    change ((M w).restrict (I (r i (f w)))) A ≤ ((M w).restrict (I (r j (f w)))) A
    rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
    exact measure_mono (fun a ha => ⟨ha.1,(show a.1 ≤ r i (f w) from ha.2).trans (hMon _ hij)⟩)
  exact hMonCut L N


private theorem movingPrefixConvergesV9
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure W) (L : W → WithTop NNReal) (N : W → Measure (NNReal × E))
    (r : Nat → WithTop NNReal → NNReal)
    (hMon : ∀ l, Monotone (fun n => r n l))
    (hBelow : ∀ n l, 0 < l → (r n l : WithTop NNReal) < l)
    (hExh : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l → ∃ n, a ≤ r n l)
    (hPos : ∀ᵐ w ∂P, 0 < L w)
    (hSupport : ∀ᵐ w ∂P, (N w).restrict {a | (a.1 : WithTop NNReal) < L w} = N w) :
    ∀ᵐ w ∂P, ∀ A, MeasurableSet A →
      N w A = ⨆ n, (N w).restrict {a | a.1 ≤ r n (L w)} A := by
  classical
  let I (s : NNReal) : Set (NNReal × E) := {a | a.1 ≤ s}
  have hI (s : NNReal) : MeasurableSet (I s) := measurableSet_le measurable_fst measurable_const
  let E' := NNReal × E
  let cut {W : Type} (f : W → WithTop NNReal) (M : W → Measure E') (n : Nat) (w : W) :=
    (M w).restrict (I (r n (f w)))
  have hSupCut {W : Type} [MeasurableSpace W] (μ : Measure W)
      (f : W → WithTop NNReal) (M : W → Measure E')
      (hpos : ∀ᵐ w ∂μ, 0 < f w)
      (hSupport : ∀ᵐ w ∂μ, (M w).restrict {a | (a.1 : WithTop NNReal) < f w} = M w) :
      ∀ᵐ w ∂μ, ∀ A, MeasurableSet A → M w A = ⨆ n, cut f M n w A := by
    filter_upwards [hpos,hSupport] with w hp hs
    intro A hA
    have he : ⋃ n, A ∩ I (r n (f w)) = A ∩ {a : E' | (a.1 : WithTop NNReal) < f w} := by
      ext a
      constructor
      · intro ha
        obtain ⟨n,ha,hn⟩ := Set.mem_iUnion.mp ha
        exact ⟨ha,(WithTop.coe_le_coe.mpr hn).trans_lt (hBelow n _ hp)⟩
      · rintro ⟨ha,hn⟩
        obtain ⟨n,hn⟩ := hExh a.1 _ hn
        exact Set.mem_iUnion.mpr ⟨n,ha,hn⟩
    have hm : Monotone (fun n => A ∩ I (r n (f w))) :=
      fun i j hij a ha => ⟨ha.1,(show a.1 ≤ r i (f w) from ha.2).trans (hMon _ hij)⟩
    change M w A = ⨆ n, ((M w).restrict (I (r n (f w)))) A
    simp_rw [Measure.restrict_apply hA]
    rw [← hm.measure_iUnion,he,← Measure.restrict_apply hA,hs]
  exact hSupCut P L N hPos hSupport

private theorem stoppedStateLawDeterminedBySurvivingPrefixesV9
    {Ω Ω' E Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace Z]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (L : Ω → WithTop NNReal) (L' : Ω' → WithTop NNReal)
    (X : Ω → Z) (X' : Ω' → Z)
    (N : Ω → Measure (NNReal × E)) (N' : Ω' → Measure (NNReal × E))
    (hL : Measurable L) (hL' : Measurable L') (hX : Measurable X) (hX' : Measurable X')
    (hN : Measurable N) (hN' : Measurable N')
    (hPpos : ∀ᵐ w ∂P, 0 < L w) (hQpos : ∀ᵐ w ∂Q, 0 < L' w)
    (hPSupport : ∀ᵐ w ∂P, (N w).restrict {a | (a.1 : WithTop NNReal) < L w} = N w)
    (hQSupport : ∀ᵐ w ∂Q, (N' w).restrict {a | (a.1 : WithTop NNReal) < L' w} = N' w)
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l)
    (hPrefix : ∀ s : NNReal,
      Measure.map (fun w => ((L w,X w),(N w).restrict {a | a.1 ≤ s}))
        (P.restrict {w | (s : WithTop NNReal) < L w}) =
      Measure.map (fun w => ((L' w,X' w),(N' w).restrict {a | a.1 ≤ s}))
        (Q.restrict {w | (s : WithTop NNReal) < L' w})) :
    Measure.map (fun w => ((L w,X w),N w)) P =
      Measure.map (fun w => ((L' w,X' w),N' w)) Q := by
  classical
  obtain ⟨r,hr,hFin,hMon,hBelow,hExh⟩ := measurableFiniteCutoffsExhaustLifetimeV9 v hDense
  let cutP (n : Nat) (w : Ω) := (N w).restrict {a | a.1 ≤ r n (L w)}
  let cutQ (n : Nat) (w : Ω') := (N' w).restrict {a | a.1 ≤ r n (L' w)}
  have hEq (n : Nat) :
      Measure.map (fun w => ((L w,X w),cutP n w)) P =
        Measure.map (fun w => ((L' w,X' w),cutQ n w)) Q :=
    jointPrefixLawSelectedByFiniteClockChoiceV9 P Q L L' X X' N N' hL hL' hX hX' hN hN'
      hPpos hQpos (r n) (hr n) (hFin n) (hBelow n) hPrefix
  exact jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9 P Q
    (fun w => (L w,X w)) (fun w => (L' w,X' w)) (hL.prodMk hX) (hL'.prodMk hX')
    N N' hN hN' cutP cutQ
    (movingPrefixMeasurableV9 L N hL hN r hr hFin)
    (movingPrefixMeasurableV9 L' N' hL' hN' r hr hFin) hEq
    (movingPrefixMonotoneV9 L N r hMon) (movingPrefixMonotoneV9 L' N' r hMon)
    (movingPrefixConvergesV9 P L N r hMon hBelow hExh hPpos hPSupport)
    (movingPrefixConvergesV9 Q L' N' r hMon hBelow hExh hQpos hQSupport)

private theorem countableNonnegativeCutoffsApproximateEveryLifetimeV9 :
    ∃ v : Nat → NNReal, ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ℚ
  let v (n : Nat) := ((f n : ℚ) : ℝ).toNNReal
  refine ⟨v,?_⟩
  intro a l ha
  by_cases h : l = ⊤
  · obtain ⟨x,hx,_⟩ := exists_rat_btwn (lt_add_one (a : ℝ))
    obtain ⟨n,rfl⟩ := hf x
    exact ⟨n,(Real.lt_toNNReal_iff_coe_lt.mpr hx).le,by rw [h]; exact WithTop.coe_lt_top _⟩
  · obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp h
    have hab : a < b := WithTop.coe_lt_coe.mp (ha.trans_eq hb.symm)
    obtain ⟨x,hx,hy⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hab)
    obtain ⟨n,rfl⟩ := hf x
    refine ⟨n,(Real.lt_toNNReal_iff_coe_lt.mpr hx).le,?_⟩
    rw [← hb,WithTop.coe_lt_coe]
    have hx0 := (NNReal.coe_nonneg a).trans hx.le
    exact NNReal.coe_lt_coe.mp (by simpa [v,Real.coe_toNNReal _ hx0] using hy)

private theorem stoppedExcursionMatchesReferenceStateFromNormalizedWindowsV9
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure W) [IsProbabilityMeasure P']
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (hSupport : ∀ᵐ w ∂P, (config w).restrict {a | (a.1 : WithTop NNReal) < life w} = config w)
    (L : W → WithTop NNReal) (J : W → Option ExcursionMarkV2)
    (C Nf : W → Measure (NNReal × ExcursionMarkV2))
    (hL : Measurable L) (hJ : Measurable J) (hC : Measurable C) (hNf : Measurable Nf)
    (hLpos : ∀ᵐ w ∂P', 0 < L w)
    (hSupport' : ∀ᵐ w ∂P', (C w).restrict {a | (a.1 : WithTop NNReal) < L w} = C w) :
    let Q (s : NNReal) := (P {w | (s : WithTop NNReal) < life w})⁻¹ •
      P.restrict {w | (s : WithTop NNReal) < life w}
    let R (s : NNReal) : Set (NNReal × ExcursionMarkV2) := {a | a.1 ≤ s}
    (∀ s : NNReal, Measure.map (fun w => (config w).restrict (R s)) (Q s) =
      Measure.map (fun w => (Nf w).restrict (R s)) P') →
    (∀ s t : NNReal, s ≤ t → ∀ A : Set (Measure (NNReal × ExcursionMarkV2)), MeasurableSet A →
      ∀ B : Set (Option ExcursionMarkV2), MeasurableSet B →
      P' {w | (t : WithTop NNReal) < L w ∧ (C w).restrict (R s) ∈ A ∧ J w ∈ B} =
        P' {w | (Nf w).restrict (R s) ∈ A} * ENNReal.ofReal (Real.exp (-q * (t:ℝ))) *
          P {w | term w ∈ B}) →
    Measure.map (fun w => (life w,term w,config w)) P =
      Measure.map (fun w => (L w,J w,C w)) P' := by
  dsimp only
  intro hWin hRef
  let E := NNReal × ExcursionMarkV2
  let R (s : NNReal) : Set E := {a | a.1 ≤ s}
  let Q (s : NNReal) := (P {w | (s : WithTop NNReal) < life w})⁻¹ •
    P.restrict {w | (s : WithTop NNReal) < life w}
  have hPos : ∀ᵐ w ∂P, 0 < life w := by
    apply ae_iff.mpr
    have hA : MeasurableSet {w | 0 < life w} := measurableSet_lt measurable_const hLife
    rw [show {w | ¬ 0 < life w} = {w | 0 < life w}ᶜ from rfl,measure_compl hA (measure_ne_top _ _),
      measure_univ,show P {w | 0 < life w} = 1 from by simpa using hSurv 0,tsub_self]
  have hEval {W : Type} [MeasurableSpace W] (M : W → Measure E) (hM : Measurable M)
      (s : NNReal) : Measurable (fun w => (M w).restrict (R s)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simpa only [Function.comp_def,Measure.restrict_apply hA] using
      (Measure.measurable_coe (hA.inter (measurableSet_le measurable_fst measurable_const))).comp hM
  have hPrefix (s : NNReal) :
      Measure.map (fun w => ((life w,term w),(config w).restrict (R s)))
        (P.restrict {w | (s : WithTop NNReal) < life w}) =
      Measure.map (fun w => ((L w,J w),(C w).restrict (R s)))
        (P'.restrict {w | (s : WithTop NNReal) < L w}) := by
    apply jointSurvivingPrefixLawFromTailRectanglesV9 P P' life L term J
      (fun w => (config w).restrict (R s)) (fun w => (C w).restrict (R s))
      hLife hL hTerm hJ (hEval config hConfig s) (hEval C hC s) s
    intro t hst B hB A hA
    have hAeq := congrArg (fun μ : Measure (Measure E) => μ A) (hWin s)
    change (Measure.map (fun w => (config w).restrict (R s)) (Q s)) A =
      (Measure.map (fun w => (Nf w).restrict (R s)) P') A at hAeq
    rw [Measure.map_apply (hEval config hConfig s) hA,Measure.map_apply (hEval Nf hNf s) hA] at hAeq
    change P {w | (t : WithTop NNReal) < life w ∧ term w ∈ B ∧ (config w).restrict (R s) ∈ A} =
      P' {w | (t : WithTop NNReal) < L w ∧ J w ∈ B ∧ (C w).restrict (R s) ∈ A}
    have hp : {w | (t : WithTop NNReal) < life w ∧ term w ∈ B ∧ (config w).restrict (R s) ∈ A} =
      {w | (t : WithTop NNReal) < life w ∧ (config w).restrict (R s) ∈ A ∧ term w ∈ B} := by
      ext w; simp only [Set.mem_ofPred_eq]; tauto
    have hp' : {w | (t : WithTop NNReal) < L w ∧ J w ∈ B ∧ (C w).restrict (R s) ∈ A} =
      {w | (t : WithTop NNReal) < L w ∧ (C w).restrict (R s) ∈ A ∧ J w ∈ B} := by
      ext w; simp only [Set.mem_ofPred_eq]; tauto
    rw [hp,hp',stoppedExcursionLifetimeTerminalAndPriorRectangleV9 P life term config hLife q hSurv hReg s t hst A hA B hB,
      hRef s t hst A hA B hB]
    congr 2
  obtain ⟨v,hv⟩ := countableNonnegativeCutoffsApproximateEveryLifetimeV9
  have h := stoppedStateLawDeterminedBySurvivingPrefixesV9 P P' life L term J config C
    hLife hL hTerm hJ hConfig hC hPos hLpos hSupport hSupport' v hv hPrefix
  let Z := (WithTop NNReal × Option ExcursionMarkV2) × Measure E
  let assoc (z : Z) := (z.1.1,z.1.2,z.2)
  have ha : Measurable assoc := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hh := congrArg (Measure.map assoc) h
  rw [Measure.map_map ha ((hLife.prodMk hTerm).prodMk hConfig),
    Measure.map_map ha ((hL.prodMk hJ).prodMk hC)] at hh
  exact hh


/- From linked_stopped_coupling_from_reference.inline.lean -/
private theorem abstractPoissonLawTransfersToMeasurableStateV9
    {Ω W E : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E)
    (state : Ω → W) (hs : Measurable state)
    (N : W → Measure E) (hN : Measurable N)
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02 P m (N ∘ state))
    (Q : Measure W) [IsProbabilityMeasure Q] (hQ : Q = Measure.map state P) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02 Q m N := by
  have hEval (A : Set E) (hA : MeasurableSet A) : Measurable (fun w => N w A) :=
    (Measure.measurable_coe hA).comp hN
  have hTest (S : Set W) (hS : MeasurableSet S) :
      Q S = P (state ⁻¹' S) := by rw [hQ,Measure.map_apply hs hS]
  refine ⟨hEval,?_,?_,?_,?_⟩
  · intro A hA hm
    have he : MeasurableSet {w : W | ∃ k : Nat, N w A = ↑k} := by
      rw [show {w : W | ∃ k : Nat, N w A = ↑k} = ⋃ k : Nat, {w : W | N w A = ↑k} by
        ext w; simp]
      exact MeasurableSet.iUnion (fun k => measurableSet_eq_fun (hEval A hA) measurable_const)
    rw [ae_iff]
    exact (hTest _ he.compl).trans (ae_iff.mp (hPRM.2.1 A hA hm))
  · intro A hA hm
    rw [hQ,Measure.map_map (hEval A hA) hs]
    exact hPRM.2.2.1 A hA hm
  · intro A hA hm
    have he : MeasurableSet {w : W | N w A = ⊤} :=
      measurableSet_eq_fun (hEval A hA) measurable_const
    rw [ae_iff]
    exact (hTest _ he.compl).trans (ae_iff.mp (hPRM.2.2.2.1 A hA hm))
  · intro ι hι A hA hd
    let e (i : ι) (x : W) := N x (A i)
    have hme (i : ι) : Measurable (e i) := hEval (A i) (hA i)
    have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hPRM.2.2.2.2 A hA hd)
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro I sets hsets
    let S := ⋂ i ∈ I, (e i) ⁻¹' sets i
    have hS : MeasurableSet S := by
      change MeasurableSet (⋂ i ∈ I, (e i) ⁻¹' sets i)
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun hi => hme i (hsets i hi)))
    have hR : state ⁻¹' S = ⋂ i ∈ I, (fun z => (N ∘ state) z (A i)) ⁻¹' sets i := by
      ext a
      simp [S,e]
    change Q S = ∏ i ∈ I, Q ((e i) ⁻¹' sets i)
    rw [hTest S hS,hR,hi I hsets]
    apply Finset.prod_congr rfl
    intro i hi
    exact (hTest ((e i) ⁻¹' sets i) (hme i (hsets i hi))).symm


private theorem simplePointSumHasSimultaneouslyIntegerOrInfiniteCountsV9
    {E : Type} [MeasurableSpace E] (N : Measure E) (A : Set E) (hA : A.Countable)
    (hEq : N = Measure.sum (fun a : A => Measure.dirac a.val)) :
    ∀ B : Set E, MeasurableSet B → (∃ k : Nat, N B = ↑k) ∨ N B = ⊤ := by
  classical
  intro B hB
  rw [hEq,Measure.sum_apply _ hB]
  let U : Set A := {a | a.val ∈ B}
  have hD (a : A) : Measure.dirac a.val B =
      U.indicator (fun _ => (1 : ENNReal)) a := by
    rw [Measure.dirac_apply' _ hB]
    by_cases ha : a.val ∈ B <;> simp [U,ha]
  simp_rw [hD]
  rw [← tsum_subtype]
  by_cases hfin : U.Finite
  · letI := hfin.fintype
    left
    exact ⟨Fintype.card U,by rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]⟩
  · letI : Infinite U := Set.infinite_coe_iff.mpr hfin
    right
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

private theorem stoppedPoissonCouplingAssembledFromReferenceStateV9
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure W) [IsProbabilityMeasure P']
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (n : Measure ExcursionMarkV2) [SigmaFinite n] (q : ℝ)
    (hInf : MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤})
    (hRate : n {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤} = ENNReal.ofReal q)
    (N : W → Measure (NNReal × ExcursionMarkV2))
    (hN : Measurable N)
    (hPrm : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P'
      ((Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))).prod n) N)
    (L : W → WithTop NNReal) (J : W → Option ExcursionMarkV2)
    (C : W → Measure (NNReal × ExcursionMarkV2))
    (hL : Measurable L) (hJ : Measurable J) (hC : Measurable C) :
    let E := ExcursionMarkV2
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let f : W → State := fun w => (N w,L w,J w,C w)
    let actual (w : Ω) := (life w,term w,config w)
    (∀ᵐ z ∂Measure.map f P', ∃ A : Set Marked,
      A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
      (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
       else ∃ m : E, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧
         excursionLifetimeV2 m = ⊤ ∧
         ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal))) →
    Measure.map actual P = Measure.map (fun w => (L w,J w,C w)) P' →
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet {z : E | excursionLifetimeV2 z = ⊤} ∧
      n {z : E | excursionLifetimeV2 z = ⊤} = ENNReal.ofReal q ∧
      ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
        @Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 State Marked inferInstance inferInstance Q hQ
          ((Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))).prod n) (fun z => z.1) ∧
        (∀ᵐ z ∂Q, ∃ A : Set Marked,
          A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
          (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
          z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
          z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
          (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
           else ∃ m : E, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧
             excursionLifetimeV2 m = ⊤ ∧
             ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
        Measure.map actual P = Measure.map (fun z : State => z.2) Q := by
  dsimp only
  intro hGood hLaw
  let Marked := NNReal × ExcursionMarkV2
  let State := Measure Marked × WithTop NNReal × Option ExcursionMarkV2 × Measure Marked
  let f : W → State := fun w => (N w,L w,J w,C w)
  have hf : Measurable f := hN.prodMk (hL.prodMk (hJ.prodMk hC))
  let Q := Measure.map f P'
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hf.aemeasurable
  let m := (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))).prod n
  have hP₀ : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02 Q m (fun z : State => z.1) :=
    abstractPoissonLawTransfersToMeasurableStateV9 P' m f hf Prod.fst measurable_fst hPrm.1 Q rfl
  have hP₁ : ∀ᵐ z ∂Q, ∀ A : Set Marked, MeasurableSet A →
      (∃ k : Nat, z.1 A = ↑k) ∨ z.1 A = ⊤ := by
    filter_upwards [hGood] with z ⟨A,hAc,_,_,hN,_⟩
    exact simplePointSumHasSimultaneouslyIntegerOrInfiniteCountsV9 z.1 A hAc hN
  refine ⟨n,inferInstance,hInf,hRate,Q,inferInstance,⟨hP₀,hP₁⟩,hGood,?_⟩
  rw [show Q = Measure.map f P' from rfl, Measure.map_map measurable_snd hf]
  exact hLaw

private theorem finalizeLinkedCoupling
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term) (hConfig : Measurable config)
    (q : Real) (hq : 0 ≤ q)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q*(s : Real))))
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (hReg :
      let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let prior (s : NNReal) (w : Omega) :=
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else ((life w).untopD 0-s : NNReal),
        term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1-s,a.2)))
    ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2)))
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet A → MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
          P {w | actual w ∈ B}) :
    let E := ExcursionMarkV2
    let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun w => (life w, term w, config w)
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet Einf ∧
      n Einf = ENNReal.ofReal q ∧
      ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
        @Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 State Marked inferInstance inferInstance Q hQ
          ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) (fun z => z.1) ∧
        (∀ᵐ z ∂Q, ∃ A : Set Marked,
          A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
          (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
          z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
          z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
          (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
           else ∃ m : E, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧
             excursionLifetimeV2 m = ⊤ ∧
             ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
        Measure.map actual P = Measure.map (fun z : State => z.2) Q := by
  classical
  dsimp only
  let E := ExcursionMarkV2
  let Marked := NNReal × E
  let I : Set E := {a | excursionLifetimeV2 a = ⊤}
  let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
  obtain ⟨hI,νf,νk,hvf,hvk,hf0,hk0,hkm,hRate,hν,hWin⟩ :=
    stoppedExcursionIntensitySplitV9 P life term config hLife hTerm hConfig q hq hSurv hReg hTerminal hPoints
  letI : SigmaFinite νf := hvf
  letI : IsFiniteMeasure νk := hvk
  letI : Nonempty E := canonicalExcursionMarkSpaceNonemptyV9
  obtain ⟨v,hv⟩ := countableNonnegativeCutoffsApproximateEveryLifetimeV9
  obtain ⟨sτ,W,mW,R,pR,N,hN,hPN,hPF,hPK,hInd,hAtoms,hFAtoms,hKAtoms⟩ :=
    simpleSplitMarkedPoissonReferenceV10 E νf νk I hI hf0 hk0
  letI : SigmaFinite τ := sτ
  letI : MeasurableSpace W := mW
  letI : IsProbabilityMeasure R := pR
  let F (w : W) := (N w).restrict (Prod.snd ⁻¹' Iᶜ)
  let K (w : W) := (N w).restrict (Prod.snd ⁻¹' I)
  have hRest (U : Set Marked) (hU : MeasurableSet U) :
      Measurable (fun μ : Measure Marked => μ.restrict U) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simpa only [Function.comp_def,Measure.restrict_apply hS] using Measure.measurable_coe (hS.inter hU)
  have hF : Measurable F := (hRest _ (measurable_snd hI.compl)).comp hN
  have hK : Measurable K := (hRest _ (measurable_snd hI)).comp hN
  have hτ (s t : NNReal) (hst : s ≤ t) : τ (Ioc s t) = (↑(t-s):ENNReal) := by
    have he : s + (t-s) = t := by rw [add_comm,tsub_add_cancel_of_le hst]
    simpa only [he] using localTimeLebesgueMassOfShiftedWindowV9 s (t-s)
  have hZero (h0 : q = 0) : ∀ᵐ w ∂ P, term w = none := by
    have hs : SurvivalLaw P life 0 := h0 ▸ hSurv
    have ht : ∀ᵐ w ∂ P, life w = ⊤ → term w = none := by
      filter_upwards [hTerminal] with w hw h
      simpa only [if_pos h] using hw
    exact (zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9 P life term hLife hs ht).mono (fun _ h => h.2)
  obtain ⟨L,J,hL,hJ,hRace,hTrace,hT⟩ :=
    coupledLethalFirstOccurrenceV9 P term hTerm q hq hZero I hI νk hkm hν τ hτ
      R K hK hPK hKAtoms v hv
  let C (w : W) := (N w).restrict {a : Marked | (a.1 : WithTop NNReal) < L w}
  have hC : Measurable C :=
    (restrictMeasureBelowClockMeasurableV9 (Prod.fst : Marked → NNReal) measurable_fst v hv).comp
      (hN.prodMk hL)
  have hAlive0 : R {w | ((0:NNReal):WithTop NNReal) < L w} = 1 := by
    have he := hT 0 Set.univ MeasurableSet.univ
    have hAll : ({w | True} : Set Omega) = Set.univ := Set.setOf_true
    simpa [hAll] using he
  have hRaces : ∀ᵐ w ∂ R, ∀ k, (v k : WithTop NNReal) < L w →
      K w (Ioc 0 (v k) ×ˢ I) = 0 := by
    filter_upwards [hRace] with w hw
    intro k
    exact (hw.1 (v k)).mp
  have hKLower := positiveKillingTimeBoundsEveryRepresentedLethalPointV9 R K L hL I hI v hv hAlive0 hRaces
  have hPos : ∀ᵐ w ∂ R, 0 < L w := hKLower.mono (fun _ h => by simpa using h.1)
  have hPast (s : NNReal) : ∀ᵐ w ∂ R, (s : WithTop NNReal) < L w →
      (C w).restrict {a | a.1 ≤ s} = (F w).restrict {a | a.1 ≤ s} := by
    filter_upwards [hAtoms,hKLower] with w ⟨A,_,hp,_,he⟩ hLower hw
    have hAtomK : K w = Measure.sum
        (fun a : ↑(A ∩ (Prod.snd ⁻¹' I)) => Measure.dirac a.val) := by
      change (N w).restrict _ = _
      rw [he,restrictDiracSetSumEqualsIntersectedPointSetV9 _ _ (measurable_snd hI)]
    exact stoppedReferencePrefixEqualsFiniteMarkRestrictionV9 (N w) A he I hI (L w) s hw
      (fun a ha hIa => hLower.2 _ (fun b hb => hp b hb.1) hAtomK a ⟨ha,hIa⟩ hIa)
  have hPastRect (s t : NNReal) (hst : s ≤ t) (A : Set (Measure Marked)) (hA : MeasurableSet A)
      (B : Set (Option E)) (hB : MeasurableSet B) :
      R {w | (t : WithTop NNReal) < L w ∧ (C w).restrict {a | a.1 ≤ s} ∈ A ∧ J w ∈ B}
      = R {w | (F w).restrict {a | a.1 ≤ s} ∈ A} *
        ENNReal.ofReal (Real.exp (-q * (t:ℝ))) * P {w | term w ∈ B} := by
    have h := killedReferenceTailRectanglesFromIndependentRestrictionsV9 R F K hF hK hInd
      L J C hPast (fun t B hB => by
        obtain ⟨D,hD,he⟩ := hTrace t B hB
        exact ⟨D,hD,he.symm.mono (fun w hw => Iff.of_eq hw)⟩) s t hst A hA B hB
    rw [h,hT t B hB,mul_assoc]
  have hActSupport : ∀ᵐ w ∂ P,
      (config w).restrict {a | (a.1 : WithTop NNReal) < life w} = config w := by
    filter_upwards [hPoints] with w ⟨A,_,hA,_,hC,_⟩
    exact atomicMeasureSupportedBelowClockV9 (config w) A (life w) hC (fun a ha => (hA a ha).2.1)
  have hRefSupport (w : W) : (C w).restrict {a | (a.1 : WithTop NNReal) < L w} = C w := by
    let B : Set Marked := {a | (a.1 : WithTop NNReal) < L w}
    have hB : MeasurableSet B :=
      measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) measurable_const
    change ((N w).restrict B).restrict B = (N w).restrict B
    rw [Measure.restrict_restrict hB,Set.inter_self]
  have hWin' := stoppedExcursionSurvivingPrefixLawOnSimpleReferenceV10 P R life term config hLife hConfig
    q hSurv hReg hPoints νf F hPF hFAtoms hWin
  have hLaw := stoppedExcursionMatchesReferenceStateFromNormalizedWindowsV9 P R life term config
    hLife hTerm hConfig q hSurv hReg hActSupport L J C F hL hJ hC hF hPos
    (Filter.Eventually.of_forall hRefSupport) hWin' hPastRect
  obtain ⟨D,hD,hSep⟩ := excursionMarksAndTimesCountableSeparatingTestsV9
  letI : MeasurableSpace.CountablySeparated Marked := by
    constructor
    constructor
    exact ⟨Set.range D,Set.countable_range D,Set.forall_mem_range.mpr hD,
      fun x _ y _ h => hSep x y (fun j => h (D j) ⟨j,rfl⟩)⟩
  let DE (j : Nat) : Set E := (fun a : E => ((0:NNReal),a)) ⁻¹' D j
  have hDE (j : Nat) : MeasurableSet (DE j) := (measurable_const.prodMk measurable_id) (hD j)
  have hSepE (a b : E) (h : ∀ j, a ∈ DE j ↔ b ∈ DE j) : a = b :=
    congrArg Prod.snd (hSep ((0:NNReal),a) ((0:NNReal),b) h)
  let n := νf + νk
  let m := τ.prod n
  let S := spanningSets m
  have hS (k : Nat) : MeasurableSet (S k) := measurableSet_spanningSets _ _
  have hMonoS : Monotone S := monotone_spanningSets m
  have hCoverS : ⋃ k, S k = Set.univ := iUnion_spanningSets m
  have hFiniteS (k : Nat) : ∀ᵐ w ∂ R, N w (S k) ≠ ⊤ := by
    filter_upwards [hPN.1.2.1 (S k) (hS k) (measure_spanningSets_lt_top _ _)] with w ⟨j,hj⟩
    exact hj.trans_ne (ENNReal.natCast_ne_top j)
  have hGA := stoppedReferenceStateRetainsSimpleAtomsAndRestrictionV9 R N L J hN hL hJ
    Prod.fst measurable_fst v hv D hD hSep S hS hMonoS hCoverS hFiniteS hAtoms
  have hKFinite (k : Nat) : ∀ᵐ w ∂ R, K w (Ioc 0 (k:NNReal) ×ˢ I) ≠ ⊤ := by
    have hMi : τ.prod νk (Ioc 0 (k:NNReal) ×ˢ I) < ⊤ := by
      rw [Measure.prod_prod,hτ 0 k zero_le,tsub_zero]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
    filter_upwards [hPK.1.2.1 _ (measurableSet_Ioc.prod hI) hMi] with w ⟨j,hj⟩
    exact hj.trans_ne (ENNReal.natCast_ne_top j)
  have hKGeometry := pushforwardKillingGeometryForEveryChosenSimpleRepresentationV9 R N K L J C
    hN hL hJ hC I hI (fun _ => rfl) hKFinite DE hDE hSepE v hv hRace
  have hGood : ∀ᵐ z ∂ Measure.map (fun w => (N w,L w,J w,C w)) R, ∃ A : Set Marked,
      A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
      (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
       else ∃ b : E, z.2.2.1 = some b ∧ (z.2.1.untopD 0,b) ∈ A ∧
         excursionLifetimeV2 b = ⊤ ∧
         ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal)) := by
    filter_upwards [hGA,hKGeometry] with z ⟨A,hA,hp,hs,hN,hStop⟩ hkill
    exact ⟨A,hA,hp,hs,hN,hStop,hkill A hp hs hN⟩
  exact stoppedPoissonCouplingAssembledFromReferenceStateV9 P R life term config n q hI hRate
    N hN hPN L J C hL hJ hC hGood hLaw


open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
open MeasureTheory Filter Set Kyprianou.Ch06
open MeasureTheory Filter
open Kyprianou.Ch06
set_option autoImplicit false


private theorem finalizeBridge0
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term) (hConfig : Measurable config)
    (q : Real) (hq : 0 ≤ q)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q*(s : Real))))
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (hReg :
      let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let prior (s : NNReal) (w : Omega) :=
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else ((life w).untopD 0-s : NNReal),
        term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1-s,a.2)))
    ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2)))
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet A → MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
          P {w | actual w ∈ B}) :
    let E := ExcursionMarkV2
    let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun w => (life w, term w, config w)
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet Einf ∧
      n Einf = ENNReal.ofReal q ∧
      (q = 0 → ∃ N : Omega → Measure Marked,
          (∀ᵐ w ∂P, N w = config w) ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N) ∧
      ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q
          ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) (fun z => z.1) ∧
        (∀ᵐ z ∂Q, ∃ A : Set Marked,
          A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
          (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
          z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
          z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
          (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
           else ∃ m : E, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧
             excursionLifetimeV2 m = ⊤ ∧
             ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
        Measure.map actual P = Measure.map (fun z : State => z.2) Q := by
  dsimp only
  obtain ⟨n, hn, he, hm, Q, hQ, hp, hc, hl⟩ :=
    finalizeLinkedCoupling P life term config hLife hTerm hConfig q hq
      hSurv hPoints hTerminal hReg
  refine ⟨n, hn, he, hm, ?_, Q, hQ, hp, hc, hl⟩
  intro hzero
  have hr : ∀ᵐ z ∂Q, z.2.2.2 = z.1.restrict
      {a : NNReal × ExcursionMarkV2 | (a.1 : WithTop NNReal) < z.2.1} := by
    filter_upwards [hc] with z hz
    obtain ⟨A,h1,h2,h3,h4,hh,h6⟩ := hz
    exact hh
  exact zeroKillingPRMFromLinkedCouplingAndPointsV8 P life term config hLife hTerm hPoints
    hConfig q hSurv n Q hQ hp hr hl hzero



private theorem finalizeBridge1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let E := ExcursionMarkV2
    let config := preterminalExcursionConfigurationV2 X L
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun omega => (life omega, term omega, config omega)
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet Einf ∧
      n Einf < ⊤ ∧
      (∀ t : NNReal,
        P {omega | (t : WithTop NNReal) < life omega} =
          ENNReal.ofReal (Real.exp (-((n Einf).toReal) * (t : Real)))) ∧
      (P {omega | ∀ t : NNReal, X t omega = 0} = 1 →
        n = 0 ∧ ∀ᵐ omega ∂P,
          life omega = ⊤ ∧ term omega = none ∧ config omega = 0) ∧
      (P {omega | ¬ BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        n Einf = 0 ∧
        ∃ N : Omega → Measure Marked,
          (∀ᵐ omega ∂P, N omega = config omega) ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N) ∧
      (P {omega | BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        (P {omega | ∀ t : NNReal, X t omega = 0} ≠ 1 → 0 < n Einf) ∧
        ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
          letI : IsProbabilityMeasure Q := hQ
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) (fun z => z.1) ∧
          (∀ᵐ z ∂Q, ∃ A : Set Marked,
            A.Countable ∧
            (∀ a ∈ A, 0 < a.1) ∧
            (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
            z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
            z.2.2.2 = z.1.restrict
              {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
            (if z.2.1 = ⊤ then
              z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
            else
              ∃ m : E, z.2.2.1 = some m ∧
                (z.2.1.untopD 0, m) ∈ A ∧ excursionLifetimeV2 m = ⊤ ∧
                ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ →
                  z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
          Measure.map actual P = Measure.map (fun z : State => z.2) Q) := by
  classical
  by_cases hZero : P {w | ∀ t : NNReal, X t w = 0} = 1
  · exact Bridges.zeroProcessCanonicalExcursionLawV2 P X F L hX hLocal hComplete
      hAdapted hIndependentOfPast hZero
  dsimp only
  letI : P.IsComplete := Measure.isComplete_iff.mpr fun A hA =>
    hLocal.1.2 0 A (hComplete 0 A hA)
  have hm := canonicalExcursionConfigurationAEMeasurableV2 P X F L hX hLocal
    hComplete hAdapted hIndependentOfPast
  have hl := aemeasurable_iff_measurable.mp hm.fst
  have ht := aemeasurable_iff_measurable.mp hm.snd.fst
  have hc := aemeasurable_iff_measurable.mp hm.snd.snd
  obtain ⟨q,hq,hsurv,hunbounded,hbounded⟩ :=
    Bridges.canonicalExcursionLifetimeExponentialLawV2 P X F L hX hLocal hComplete
      hAdapted hIndependentOfPast
  have hterminal : ∀ᵐ w ∂P, if totalLocalTimeV2 L w = ⊤ then
      terminalExcursionV2 X L w = none else
        ∃ m : ExcursionMarkV2, terminalExcursionV2 X L w = some m ∧
          excursionLifetimeV2 m = ⊤ := by
    filter_upwards [canonicalTerminalExcursionInfiniteV2 P X F L hX hLocal
      hComplete hAdapted hIndependentOfPast] with w hw
    split
    · rename_i he
      simp [terminalExcursionV2,he]
    · rename_i he
      exact hw he
  have hpoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧
        (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      preterminalExcursionConfigurationV2 X L w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < totalLocalTimeV2 L w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite) := by
    filter_upwards [] with w
    let A : Set (NNReal × ExcursionMarkV2) := {a | 0 < a.1 ∧
      (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
      indexedExcursionV2 X L a.1 w = some a.2}
    refine ⟨A,Bridges.preterminalExcursionConfigurationCountableV2 X L w,?_,?_,rfl,?_⟩
    · intro a ha
      refine ⟨ha.1,ha.2.1,?_⟩
      have hex : ∃ t : NNReal, a.1 < L t w := by
        by_contra hn
        apply not_le_of_gt ha.2.1
        apply iSup_le
        intro t
        exact WithTop.coe_le_coe.mpr (le_of_not_gt fun hh => hn ⟨t,hh⟩)
      obtain ⟨T,hT⟩ := hex
      have hb : excursionInverseClockV2 L a.1 w ≠ ⊤ :=
        ne_of_lt ((sInf_le (show (T : WithTop NNReal) ∈
          ((fun t : NNReal => (t : WithTop NNReal)) '' {t | a.1 < L t w}) from
            ⟨T,hT,rfl⟩)).trans_lt (WithTop.coe_lt_top T))
      have hz := ha.2.2
      unfold indexedExcursionV2 at hz
      rcases hd : indexedExcursionDataV2 X L a.1 w with _ | data
      · simp [hd] at hz
      · simp only [hd,Option.bind_some] at hz
        split at hz
        next hv =>
          have he : data = a.2.val := congrArg Subtype.val (Option.some.inj hz)
          unfold indexedExcursionDataV2 at hd
          dsimp only at hd
          split at hd
          next hab =>
            have hdata := Option.some.inj hd
            unfold excursionLifetimeV2
            rw [← he,← hdata]
            exact WithTop.coe_ne_top
          next => contradiction
        next => contradiction
    · intro a ha b hb he
      apply Prod.ext he
      exact Option.some.inj (ha.2.2.symm.trans (by rw [he]; exact hb.2.2))
    · intro H δ hH hδ
      apply (Bridges.finiteLongExcursionMarksBeforeSurvivingLabelV2 X L w H δ hH hδ).subset
      intro a ha
      exact ⟨ha.1.1,ha.2.1,ha.1.2.2,ha.2.2⟩
  have hreg := Bridges.canonicalExcursionStrictTailRegenerationV2 P X F L hX hLocal
    hComplete hAdapted hIndependentOfPast
  obtain ⟨n,hn,hEinf,hRate,hUnkilled,Q,hQ,hPRM,hA,hLaw⟩ :=
    finalizeBridge0 P
      (totalLocalTimeV2 L) (terminalExcursionV2 X L) (preterminalExcursionConfigurationV2 X L)
      hl ht hc q hq hsurv hpoints hterminal hreg
  refine ⟨n,hn,hEinf,?_,?_,?_,?_,?_⟩
  · rw [hRate]
    exact ENNReal.ofReal_lt_top
  · intro t
    rw [hRate,ENNReal.toReal_ofReal hq]
    exact hsurv t
  · intro h
    exact (hZero h).elim
  · intro hu
    have hq0 := hunbounded hu
    refine ⟨?_,hUnkilled hq0⟩
    rw [hRate,hq0,ENNReal.ofReal_zero]
  · intro hb
    refine ⟨?_,Q,hQ,hPRM,hA,hLaw⟩
    intro hz
    rw [hRate]
    exact ENNReal.ofReal_pos.mpr (hbounded hb hz)



theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let E := ExcursionMarkV2
    let config := preterminalExcursionConfigurationV2 X L
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun omega => (life omega, term omega, config omega)
    Measurable excursionLifetimeV2 ∧
    Measurable excursionDepthV2 ∧
    Measurable excursionTerminalHeightV2 ∧
    AEMeasurable actual P ∧
    (∀ᵐ omega ∂P, ∀ s : NNReal, ∀ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L s omega = some z →
      ∃ m : E, m.val = z ∧ indexedExcursionV2 X L s omega = some m) ∧
    (∀ᵐ omega ∂P,
      ({a : Marked | 0 < a.1 ∧
        (a.1 : WithTop NNReal) < life omega ∧
        indexedExcursionV2 X L a.1 omega = some a.2}).Countable ∧
      (life omega ≠ ⊤ →
        ∃ m : E, term omega = some m ∧ excursionLifetimeV2 m = ⊤)) ∧
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet Einf ∧
      n Einf < ⊤ ∧
      (∀ t : NNReal,
        P {omega | (t : WithTop NNReal) < life omega} =
          ENNReal.ofReal (Real.exp (-((n Einf).toReal) * (t : Real)))) ∧
      (P {omega | ∀ t : NNReal, X t omega = 0} = 1 →
        n = 0 ∧ ∀ᵐ omega ∂P,
          life omega = ⊤ ∧ term omega = none ∧ config omega = 0) ∧
      (P {omega | ¬ BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        n Einf = 0 ∧
        ∃ N : Omega → Measure Marked,
          (∀ᵐ omega ∂P, N omega = config omega) ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N) ∧
      (P {omega | BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        (P {omega | ∀ t : NNReal, X t omega = 0} ≠ 1 → 0 < n Einf) ∧
        ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
          letI : IsProbabilityMeasure Q := hQ
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) (fun z => z.1) ∧
          (∀ᵐ z ∂Q, ∃ A : Set Marked,
            A.Countable ∧
            (∀ a ∈ A, 0 < a.1) ∧
            (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
            z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
            z.2.2.2 = z.1.restrict
              {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
            (if z.2.1 = ⊤ then
              z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
            else
              ∃ m : E, z.2.2.1 = some m ∧
                (z.2.1.untopD 0, m) ∈ A ∧ excursionLifetimeV2 m = ⊤ ∧
                ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ →
                  z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
          Measure.map actual P = Measure.map (fun z : State => z.2) Q) := by

  dsimp only
  obtain ⟨hm1, hm2, _hm3⟩ := Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hinst : (instMeasurableOptionExcursionV2 : MeasurableSpace (Option NNReal)) =
      instMeasurableSpaceOption_definitions := by
    apply MeasurableSpace.ext
    intro A
    unfold instMeasurableOptionExcursionV2 instMeasurableSpaceOption_definitions
    rw [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_comap]
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨Sum.swap ⁻¹' B, ?_, ?_⟩
      · exact hB.preimage (measurable_fun_sum measurable_inr measurable_inl)
      · ext a
        cases a <;> rfl
    · rintro ⟨B, hB, rfl⟩
      refine ⟨Sum.swap ⁻¹' B, ?_, ?_⟩
      · exact hB.preimage (measurable_fun_sum measurable_inr measurable_inl)
      · ext a
        cases a <;> rfl
  have hm3' : @Measurable ExcursionMarkV2 (Option NNReal)
      instMeasurableSpaceExcursionMarkV2 instMeasurableSpaceOption_definitions
      excursionTerminalHeightV2 := by
    rw [← hinst]
    exact _hm3
  refine ⟨hm1, hm2, hm3', canonicalExcursionConfigurationAEMeasurableV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast, ?_, ?_, ?_⟩
  · filter_upwards [canonicalIndexedExcursionDataValidV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast] with w hw
    intro s z hz
    exact Bridges.liftValidIndexedExcursionV2 X L s w z hz (hw s z hz)
  · filter_upwards [canonicalTerminalExcursionInfiniteV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast] with w hw
    exact ⟨Kyprianou.Ch06.Bridges.preterminalExcursionConfigurationCountableV2 X L w, hw⟩
  · exact finalizeBridge1 P X F L hX hLocal hComplete hAdapted hIndependentOfPast


