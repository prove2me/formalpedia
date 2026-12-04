-- Prove2me | solution 1 for simpleSplitMarkedPoissonReferenceV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:13:32.300681+00:00
-- url     : https://prove2.me/submissions/615eeb81-6ede-41cf-ad09-9fa18d896dce

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_86.hex_95.Thm_Kyprianou_Ch02_abstractPRMRestrictionV8
import Theorems.hex_a9.hex_2e.Thm_ProbabilityTheory_indepFun_poissonRandomMeasure_families
import Theorems.hex_e7.hex_43.Thm_poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
import Theorems.hex_32.hex_31.Thm_simpleLocalTimePoissonFamilyV10
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal
set_option autoImplicit false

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

theorem solution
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
