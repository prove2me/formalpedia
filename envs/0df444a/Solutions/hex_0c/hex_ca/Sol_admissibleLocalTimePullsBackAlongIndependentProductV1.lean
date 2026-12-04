-- Prove2me | solution 1 for admissibleLocalTimePullsBackAlongIndependentProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:52:49.367585+00:00
-- url     : https://prove2.me/submissions/351b3e9c-6fb4-4549-a9dc-1e1949cad49a

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem probabilityProductFirstCylinderV1 {Ω E : Type} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (S : Set Ω) : (P.prod mu) (Prod.fst ⁻¹' S) = P S := by
  have he : (Prod.fst : Ω × E → Ω) ⁻¹' S = S ×ˢ (univ : Set E) := by ext z; simp
  rw [he,Measure.prod_prod,measure_univ,mul_one]

private theorem probabilityProductFirstAEV1 {Ω E : Type} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (p : Ω → Prop) :
    (∀ᵐ z ∂(P.prod mu), p z.1) ↔ ∀ᵐ w ∂P, p w := by
  rw [ae_iff,ae_iff]
  change (P.prod mu) (Prod.fst ⁻¹' {w | ¬p w}) = 0 ↔ P {w | ¬p w} = 0
  rw [probabilityProductFirstCylinderV1 P mu]

theorem realLevyProcessPullsBackAlongIndependentProductV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (X : NNReal → Ω → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess (P.prod mu) (fun t z => X t z.1) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  refine ⟨fun t => (hm t).comp measurable_fst, ?_, ?_, ?_, ?_⟩
  · exact (probabilityProductFirstAEV1 P mu _).mpr h0
  · intro s t
    have hmap : Measure.map (Prod.fst : Ω × E → Ω) (P.prod mu) = P := by
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ Prod.fst) _ =
      Measure.map (X t ∘ Prod.fst) _
    rw [← Measure.map_map hDelta measurable_fst,← Measure.map_map (hm t) measurable_fst,hmap]
    exact hS s t
  · intro n times htimes A hA
    have he := hI n times htimes A hA
    simp_rw [← probabilityProductFirstCylinderV1 P mu] at he
    exact he
  · exact (probabilityProductFirstAEV1 P mu _).mpr hPath

open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem stoppedInformationLevelIntersectionV1
    {Ω : Type} (F : NNReal → MeasurableSpace Ω) (T : Ω → WithTop NNReal)
    (hT : IsStopTime F T)
    (A : Set Ω) (hA : @MeasurableSet Ω (InformationAtStop F T) A) :
    ∀ t : NNReal, @MeasurableSet Ω (F t) (A ∩ {w | T w ≤ (t:WithTop NNReal)}) := by
  let C : Set (Set Ω) := {S | ∀ t : NNReal,
    @MeasurableSet Ω (F t) (S ∩ {w | T w ≤ (t:WithTop NNReal)})}
  change @MeasurableSet Ω (MeasurableSpace.generateFrom C) A at hA
  letI : MeasurableSpace Ω := MeasurableSpace.generateFrom C
  apply MeasurableSpace.generateFrom_induction C
    (fun S _ => ∀ t : NNReal,
      @MeasurableSet Ω (F t) (S ∩ {w | T w ≤ (t:WithTop NNReal)}))
    _ _ _ _ A hA
  · intro S hS _
    exact hS
  · intro t
    simp
  · intro S _ hs t
    let H : Set Ω := {w | T w ≤ (t:WithTop NNReal)}
    have he : Sᶜ ∩ H = H \ (S ∩ H) := by
      ext w
      simp only [mem_inter_iff,mem_compl_iff,mem_diff]
      tauto
    change @MeasurableSet Ω (F t) (Sᶜ ∩ H)
    rw [he]
    exact @MeasurableSet.diff _ (F t) _ _ (hT t) (hs t)
  · intro S _ hs t
    let H : Set Ω := {w | T w ≤ (t:WithTop NNReal)}
    have he : (⋃ n, S n) ∩ H = ⋃ n, S n ∩ H := by
      ext w
      simp [and_assoc,exists_and_right]
    change @MeasurableSet Ω (F t) ((⋃ n, S n) ∩ H)
    rw [he]
    letI : MeasurableSpace Ω := F t
    exact MeasurableSet.iUnion (fun n => hs n t)

private theorem projectedStoppingTimeAndHistorySectionV1
    {Ω E : Type} (F : NNReal → MeasurableSpace Ω) (e₀ : E)
    (T : Ω × E → WithTop NNReal)
    (hT : IsStopTime (fun t => (F t).comap (Prod.fst : Ω × E → Ω)) T) :
    let T₀ (w : Ω) := T (w,e₀)
    (∀ z : Ω × E, T z = T₀ z.1) ∧ IsStopTime F T₀ ∧
      ∀ A : Set (Ω × E),
        @MeasurableSet (Ω × E) (InformationAtStop (fun t => (F t).comap Prod.fst) T) A →
        let A₀ (w : Ω) := (w,e₀) ∈ A
        @MeasurableSet Ω (InformationAtStop F T₀) {w | A₀ w} ∧
          ∀ z : Ω × E, T z ≠ ⊤ → (z ∈ A ↔ A₀ z.1) := by
  let F' (t : NNReal) := (F t).comap (Prod.fst : Ω × E → Ω)
  let T₀ (w : Ω) := T (w,e₀)
  have hsat (t : NNReal) (z : Ω × E) : (T z ≤ (t:WithTop NNReal)) ↔ T₀ z.1 ≤ (t:WithTop NNReal) := by
    letI : MeasurableSpace Ω := F t
    obtain ⟨S,hS,he⟩ := MeasurableSpace.measurableSet_comap.mp (hT t)
    change z ∈ {v | T v ≤ (t:WithTop NNReal)} ↔
      (z.1,e₀) ∈ {v | T v ≤ (t:WithTop NNReal)}
    rw [← he]
    rfl
  have hs (z : Ω × E) : T z = T₀ z.1 := by
    apply le_antisymm
    · by_cases ht : T₀ z.1 = ⊤
      · rw [ht]; exact le_top
      · obtain ⟨t,ht'⟩ := WithTop.ne_top_iff_exists.mp ht
        rw [← ht']
        exact (hsat t z).mpr ht'.symm.le
    · by_cases ht : T z = ⊤
      · rw [ht]; exact le_top
      · obtain ⟨t,ht'⟩ := WithTop.ne_top_iff_exists.mp ht
        rw [← ht']
        exact (hsat t z).mp ht'.symm.le
  have hT₀ : IsStopTime F T₀ := by
    intro t
    letI : MeasurableSpace Ω := F t
    obtain ⟨S,hS,he⟩ := MeasurableSpace.measurableSet_comap.mp (hT t)
    have hEq : {w : Ω | T₀ w ≤ (t:WithTop NNReal)} = S := by
      ext w
      change (w,e₀) ∈ {v | T v ≤ (t:WithTop NNReal)} ↔ w ∈ S
      rw [← he]
      rfl
    rwa [hEq]
  refine ⟨hs,hT₀,?_⟩
  intro A hA
  let A₀ : Set Ω := {w | (w,e₀) ∈ A}
  have hLev (t : NNReal) : ∃ S : Set Ω, @MeasurableSet Ω (F t) S ∧
      Prod.fst ⁻¹' S = A ∩ {z | T z ≤ (t:WithTop NNReal)} := by
    letI : MeasurableSpace Ω := F t
    exact MeasurableSpace.measurableSet_comap.mp
      (stoppedInformationLevelIntersectionV1 F' T hT A hA t)
  constructor
  · apply MeasurableSpace.GenerateMeasurable.basic
    intro t
    obtain ⟨S,hS,he⟩ := hLev t
    have hEq : A₀ ∩ {w | T₀ w ≤ (t:WithTop NNReal)} = S := by
      ext w
      change (w,e₀) ∈ A ∩ {z | T z ≤ (t:WithTop NNReal)} ↔ w ∈ S
      rw [← he]
      rfl
    rwa [hEq]
  · intro z hz
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hz
    obtain ⟨S,_,he⟩ := hLev t
    have hh : z ∈ A ∩ {v | T v ≤ (t:WithTop NNReal)} ↔
        (z.1,e₀) ∈ A ∩ {v | T v ≤ (t:WithTop NNReal)} := by rw [← he]; rfl
    have h₂ : T (z.1,e₀) ≤ (t:WithTop NNReal) := (hsat t z).mp ht.symm.le
    simpa only [mem_inter_iff,mem_setOf_eq,ht.symm.le,h₂,and_true] using hh

theorem localTimeRegenerationPullsBackAlongIndependentProductV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu] (e₀ : E)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → Real) (L : NNReal → Ω → NNReal)
    (hReg : LocalTimeRegeneration P F X L) :
    LocalTimeRegeneration (P.prod mu) (fun t => (F t).comap Prod.fst)
      (fun t z => X t z.1) (fun t z => L t z.1) := by
  let X' (t : NNReal) (z : Ω × E) := X t z.1
  let L' (t : NNReal) (z : Ω × E) := L t z.1
  let Q := P.prod mu
  have hCylinder (S : Set Ω) : Q (Prod.fst ⁻¹' S) = P S := by
    have he : (Prod.fst : Ω × E → Ω) ⁻¹' S = S ×ˢ (univ : Set E) := by ext z; simp
    rw [he,show Q = P.prod mu from rfl,Measure.prod_prod,measure_univ,mul_one]
  intro T hT hBad A hA B hB
  let T₀ (w : Ω) := T (w,e₀)
  let A₀ : Set Ω := {w | (w,e₀) ∈ A}
  obtain ⟨hTimes,hT₀,hHist⟩ := projectedStoppingTimeAndHistorySectionV1 F e₀ T hT
  obtain ⟨hA₀,hSat⟩ := hHist A hA
  have heBad : {z : Ω × E | T z ≠ ⊤ ∧ X' ((T z).untopD 0) z ≠
        runningMaximum X' ((T z).untopD 0) z} =
      Prod.fst ⁻¹' {w : Ω | T₀ w ≠ ⊤ ∧ X ((T₀ w).untopD 0) w ≠
        runningMaximum X ((T₀ w).untopD 0) w} := by
    ext z
    simp only [mem_preimage,mem_setOf_eq]
    have ht : T z = T₀ z.1 := hTimes z
    rw [ht]
    rfl
  have hBad₀ : P {w | T₀ w ≠ ⊤ ∧ X ((T₀ w).untopD 0) w ≠
        runningMaximum X ((T₀ w).untopD 0) w} = 0 := by
    change Q _ = 0 at hBad
    rwa [heBad,hCylinder] at hBad
  have hshift (z : Ω × E) : ShiftedLocalTimeTriple X' L' T z =
      ShiftedLocalTimeTriple X L T₀ z.1 := by
    have ht : T z = T₀ z.1 := hTimes z
    simp only [ShiftedLocalTimeTriple,X',L']
    rw [ht]
    rfl
  have h1 : {z : Ω × E | T z ≠ ⊤ ∧ z ∈ A ∧ ShiftedLocalTimeTriple X' L' T z ∈ B} =
      Prod.fst ⁻¹' {w : Ω | T₀ w ≠ ⊤ ∧ w ∈ A₀ ∧ ShiftedLocalTimeTriple X L T₀ w ∈ B} := by
    ext z
    simp only [mem_preimage,mem_setOf_eq,hshift]
    by_cases hz : T z = ⊤
    · have hz0 : T₀ z.1 = ⊤ := (hTimes z).symm.trans hz
      rw [hz,hz0]
      simp
    · have ha : z ∈ A ↔ z.1 ∈ A₀ := hSat z hz
      have ht : T z = T₀ z.1 := hTimes z
      rw [ht,ha]
  have h2 : {z : Ω × E | T z ≠ ⊤ ∧ z ∈ A} =
      Prod.fst ⁻¹' {w : Ω | T₀ w ≠ ⊤ ∧ w ∈ A₀} := by
    ext z
    simp only [mem_preimage,mem_setOf_eq]
    by_cases hz : T z = ⊤
    · have hz0 : T₀ z.1 = ⊤ := (hTimes z).symm.trans hz
      rw [hz,hz0]
      simp
    · have ha : z ∈ A ↔ z.1 ∈ A₀ := hSat z hz
      have ht : T z = T₀ z.1 := hTimes z
      rw [ht,ha]
  have h3 : {z : Ω × E | OriginalLocalTimeTriple X' L' z ∈ B} =
      Prod.fst ⁻¹' {w : Ω | OriginalLocalTimeTriple X L w ∈ B} := rfl
  change Q {z | T z ≠ ⊤ ∧ z ∈ A ∧ ShiftedLocalTimeTriple X' L' T z ∈ B} =
    Q {z | T z ≠ ⊤ ∧ z ∈ A} * Q {z | OriginalLocalTimeTriple X' L' z ∈ B}
  rw [h1,h2,h3,hCylinder,hCylinder,hCylinder]
  exact hReg T₀ hT₀ hBad₀ A₀ hA₀ B hB

private theorem rightContinuousFiltrationProductProjectionV1
    {Ω E : Type} (F : NNReal → MeasurableSpace Ω) (e₀ : E)
    (hMon : Monotone F) (hRight : IsRightContinuousFiltration F) :
    IsRightContinuousFiltration (fun t => (F t).comap (Prod.fst : Ω × E → Ω)) := by
  let F' (t : NNReal) := (F t).comap (Prod.fst : Ω × E → Ω)
  intro t
  change F' t = ⨅ u : Ioi t, F' u.val
  apply le_antisymm
  · exact le_iInf (fun u => MeasurableSpace.comap_mono (hMon u.property.le))
  · apply MeasurableSpace.le_def.mpr
    intro S hS
    have hEach (u : Ioi t) : @MeasurableSet (Ω × E) (F' u.val) S :=
      MeasurableSpace.measurableSet_iInf.mp hS u
    let A : Set Ω := {w | (w,e₀) ∈ S}
    have hFact (u : Ioi t) : @MeasurableSet Ω (F u.val) A ∧ Prod.fst ⁻¹' A = S := by
      letI : MeasurableSpace Ω := F u.val
      obtain ⟨B,hB,he⟩ := MeasurableSpace.measurableSet_comap.mp (hEach u)
      have hAB : A = B := by
        ext w
        change (w,e₀) ∈ S ↔ w ∈ B
        rw [← he]
        rfl
      exact ⟨hAB.symm ▸ hB,hAB.symm ▸ he⟩
    have hA : @MeasurableSet Ω (F t) A := by
      rw [hRight t]
      exact MeasurableSpace.measurableSet_iInf.mpr (fun u => (hFact u).1)
    letI : MeasurableSpace Ω := F t
    let u : Ioi t := ⟨t+1,by exact lt_add_of_pos_right t zero_lt_one⟩
    exact MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,(hFact u).2⟩

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu] (e₀ : E)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → Real) (L : NNReal → Ω → NNReal)
    (h : IsAdmissibleLocalTimeAtMaximum P F X L) :
    IsAdmissibleLocalTimeAtMaximum (P.prod mu) (fun t => (F t).comap Prod.fst)
      (fun t z => X t z.1) (fun t z => L t z.1) := by
  obtain ⟨hF,hRight,hLm,hShape,hNotZero,hReg,hContinuous,hMarked⟩ := h
  have hF' : IsFiltration (fun t => (F t).comap (Prod.fst : Ω × E → Ω)) := by
    exact ⟨fun s t hst => MeasurableSpace.comap_mono (hF.1 hst),
      fun t => (MeasurableSpace.comap_mono (hF.2 t)).trans measurable_fst.comap_le⟩
  refine ⟨hF',rightContinuousFiltrationProductProjectionV1 F e₀ hF.1 hRight,
    fun t s hs => MeasurableSpace.measurableSet_comap.mpr ⟨(L t) ⁻¹' s,hLm t hs,rfl⟩, ?_, ?_,
    localTimeRegenerationPullsBackAlongIndependentProductV1 P mu e₀ F X L hReg, ?_, ?_⟩
  · exact (probabilityProductFirstAEV1 P mu _).mpr hShape
  · obtain ⟨t,ht⟩ := hNotZero
    refine ⟨t,?_⟩
    change 0 < (P.prod mu) (Prod.fst ⁻¹' {w : Ω | L t w ≠ 0})
    rwa [probabilityProductFirstCylinderV1 P mu]
  · intro hr
    have hr₀ : IsRegularFor P X 0 (Ici 0) := by
      change (P.prod mu) (Prod.fst ⁻¹' {w : Ω | firstEntranceTime X 0 (Ici 0) w = 0}) = 1 at hr
      rwa [probabilityProductFirstCylinderV1 P mu] at hr
    exact (probabilityProductFirstAEV1 P mu _).mpr (hContinuous hr₀)
  · intro hi
    have hi₀ : IsIrregularFor P X 0 (Ici 0) := by
      change (P.prod mu) (Prod.fst ⁻¹' {w : Ω | firstEntranceTime X 0 (Ici 0) w = 0}) = 0 at hi
      rwa [probabilityProductFirstCylinderV1 P mu] at hi
    obtain ⟨rate,hRate,marks,hm,hTail,hIID,hInd,hPath⟩ := hMarked hi₀
    refine ⟨rate,hRate,fun i z => marks i z.1,fun i => (hm i).comp measurable_fst,?_,?_,?_,?_⟩
    · intro i t
      have ht := hTail i t
      simp_rw [← probabilityProductFirstCylinderV1 P mu] at ht
      exact ht
    · intro k A hA
      have ht := hIID k A hA
      simp_rw [← probabilityProductFirstCylinderV1 P mu] at ht
      exact ht
    · intro k m A B times hA hB
      have ht := hInd k m A B times hA hB
      simp_rw [← probabilityProductFirstCylinderV1 P mu] at ht
      exact ht
    · exact (probabilityProductFirstAEV1 P mu _).mpr hPath
