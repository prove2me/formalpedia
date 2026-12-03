-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-03T03:04:28.250563+00:00
-- url     : https://prove2.me/submissions/ae383ed5-6c44-4208-b235-50fd595cd022

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

open Kyprianou.Ch09

/-- Deterministic drift process on the one-point space. -/
def n0X : ℝ≥0 → PUnit → ℝ := fun t _ => (t : ℝ)

/-- The constant bottom filtration on the one-point space. -/
def n0F : Filtration ℝ≥0 (inferInstance : MeasurableSpace PUnit) :=
  ⟨fun _ => ⊥, monotone_const, fun _ => bot_le⟩

/-- Horizon on the two-point space: `0` at `false`, `1` at `true`. -/
def n0e : Bool → WithTop ℝ≥0 :=
  fun b => if b then ((1 : ℝ≥0) : WithTop ℝ≥0) else ((0 : ℝ≥0) : WithTop ℝ≥0)

theorem n0_subset_punit (s : Set PUnit) : s = ∅ ∨ s = Set.univ := by
  by_cases hs : s = ∅
  · exact Or.inl hs
  · right
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hs
    apply Set.eq_univ_of_forall
    intro x
    have hxa : x = a := Subsingleton.elim x a
    rw [hxa]
    exact ha

theorem n0F_apply (t : ℝ≥0) : n0F t = ⊥ := rfl

theorem n0_levy : LevyFoundations.IsLevyProcess n0X (Measure.dirac PUnit.unit) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext ω
    rfl
  · intro n t _ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _hS
    show (Measure.dirac PUnit.unit)
        (⋂ i ∈ S, (fun ω ↦ n0X (t i.succ) ω - n0X (t i.castSucc) ω) ⁻¹' sets i)
      = ∏ i ∈ S, (Measure.dirac PUnit.unit)
        ((fun ω ↦ n0X (t i.succ) ω - n0X (t i.castSucc) ω) ⁻¹' sets i)
    by_cases hall : ∀ i ∈ S, ∀ ω, n0X (t i.succ) ω - n0X (t i.castSucc) ω ∈ sets i
    · have hpre : ∀ i ∈ S,
          (fun ω ↦ n0X (t i.succ) ω - n0X (t i.castSucc) ω) ⁻¹' sets i = Set.univ :=
        fun i hi => Set.eq_univ_of_forall fun ω => hall i hi ω
      have hInter : (⋂ i ∈ S,
          (fun ω ↦ n0X (t i.succ) ω - n0X (t i.castSucc) ω) ⁻¹' sets i) = Set.univ :=
        Set.eq_univ_of_forall fun ω =>
          Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun hi => hall i hi ω
      rw [hInter, measure_univ]
      symm
      apply Finset.prod_eq_one
      intro i hi
      rw [hpre i hi, measure_univ]
    · push_neg at hall
      obtain ⟨i₀, hi₀S, ω₀, hω₀⟩ := hall
      have hpre0 : (fun ω ↦ n0X (t i₀.succ) ω - n0X (t i₀.castSucc) ω) ⁻¹' sets i₀
          = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro ω hω
        exact hω₀ hω
      have hInter0 : (⋂ i ∈ S,
          (fun ω ↦ n0X (t i.succ) ω - n0X (t i.castSucc) ω) ⁻¹' sets i) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro ω hω
        exact hω₀ (Set.mem_iInter.1 (Set.mem_iInter.1 hω i₀) hi₀S)
      rw [hInter0, measure_empty]
      exact (Finset.prod_eq_zero hi₀S (by rw [hpre0, measure_empty])).symm
  · intro s h
    have hfun : LevyFoundations.increment n0X s (s + h)
        = LevyFoundations.increment n0X 0 h := by
      funext ω
      simp only [LevyFoundations.increment, n0X, NNReal.coe_add, NNReal.coe_zero,
        add_sub_cancel_left, sub_zero]
    rw [hfun]
    have hinc : LevyFoundations.increment n0X 0 h = fun _ : PUnit => (h : ℝ) := by
      funext ω
      simp [LevyFoundations.increment, n0X]
    rw [hinc]
    exact IdentDistrib.refl aemeasurable_const
  · apply Filter.Eventually.of_forall
    intro ω t
    refine ⟨?_, (t : ℝ), ?_⟩
    · exact NNReal.continuous_coe.continuousWithinAt
    · exact (NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds

theorem n0_natFiltr (t : ℝ≥0) : PerfCorrMSQ.natFiltr n0X t = ⊥ := by
  unfold PerfCorrMSQ.natFiltr
  apply iSup_eq_bot.2
  intro u
  apply iSup_eq_bot.2
  intro _
  exact MeasurableSpace.comap_const _

theorem n0_genFrom : MeasurableSpace.generateFrom
    {A : Set PUnit | ∃ N : Set PUnit, MeasurableSet N ∧
      (Measure.dirac PUnit.unit) N = 0 ∧ A ⊆ N} = ⊥ := by
  apply le_antisymm _ bot_le
  apply MeasurableSpace.generateFrom_le
  intro A hA
  obtain ⟨N, _hNm, hN0, hAN⟩ := hA
  have hN : N = ∅ := by
    by_contra hne
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hNu : N = Set.univ := Set.eq_univ_of_forall fun x => by
      have hxa : x = a := Subsingleton.elim x a
      rw [hxa]
      exact ha
    rw [hNu, measure_univ] at hN0
    exact one_ne_zero hN0
  have hA0 : A = ∅ := by
    rw [hN] at hAN
    exact Set.subset_empty_iff.1 hAN
  rw [hA0]
  exact MeasurableSpace.measurableSet_bot_iff.2 (Or.inl rfl)

theorem n0_completed : Kyprianou.Ch03.IsCompletedNaturalFiltration
    (Measure.dirac PUnit.unit) n0X n0F := by
  intro t
  rw [n0_natFiltr, n0_genFrom, n0F_apply, bot_sup_eq]

theorem n0_rightcont : ∀ t : ℝ≥0, n0F t = ⨅ s ∈ Set.Ioi t, n0F s := by
  intro t
  have hmem : (t + 1) ∈ Set.Ioi t := by
    rw [Set.mem_Ioi]
    exact_mod_cast (lt_add_one (t : ℝ))
  calc n0F t = ⊥ := n0F_apply t
    _ = ⨅ s ∈ Set.Ioi t, n0F s := by
        have hle : (⨅ s ∈ Set.Ioi t, n0F s) ≤ n0F (t + 1) :=
          le_trans (iInf_le (fun s => ⨅ _ : s ∈ Set.Ioi t, n0F s) (t + 1))
            (iInf_le (fun _ : (t + 1) ∈ Set.Ioi t => n0F (t + 1)) hmem)
        rw [n0F_apply] at hle
        exact le_antisymm bot_le hle

theorem n0_source : B1.SourceModel (Measure.dirac PUnit.unit) n0X n0F :=
  ⟨n0_levy, n0_completed, n0_rightcont⟩

theorem n0_expMax_false : B1.expMaximum n0X n0e (PUnit.unit, false) = 0 := by
  have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ n0e false} = {0} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    have he : n0e false = ((0 : ℝ≥0) : WithTop ℝ≥0) := rfl
    rw [he, WithTop.coe_le_coe]
    constructor
    · intro hle
      exact le_antisymm hle zero_le
    · intro h
      rw [h]
  show B1.pathSupAt n0X (n0e false) PUnit.unit = 0
  unfold B1.pathSupAt
  rw [hset]
  simp [n0X, Set.image_singleton]

theorem n0_expMax_true : B1.expMaximum n0X n0e (PUnit.unit, true) = 1 := by
  have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ n0e true} = Set.Iic 1 := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_Iic]
    have he : n0e true = ((1 : ℝ≥0) : WithTop ℝ≥0) := rfl
    rw [he, WithTop.coe_le_coe]
  show B1.pathSupAt n0X (n0e true) PUnit.unit = 1
  unfold B1.pathSupAt
  rw [hset]
  refine IsLUB.csSup_eq ⟨?_, ?_⟩ ⟨(1 : ℝ), 1, Set.mem_Iic.2 le_rfl, NNReal.coe_one⟩
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := hr
    show (s : ℝ) ≤ 1
    exact_mod_cast hs
  · intro b hb
    exact hb ⟨1, Set.mem_Iic.2 le_rfl, NNReal.coe_one⟩

theorem solution :
    ¬ (∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (hX : B1.SourceModel P X F),
      AEMeasurable (B1.expMaximum X e) (P.prod ν) ∧
      (∀ᵐ pair ∂(P.prod ν), 0 ≤ B1.expMaximum X e pair) ∧
      IsProbabilityMeasure ((P.prod ν).map (B1.expMaximum X e)) ∧
      (P.prod ν).map (B1.expMaximum X e) (Set.Iio 0) = 0) := by
  intro h
  letI : MeasurableSpace Bool := ⊥
  have key := @h PUnit Bool _ _ (Measure.dirac PUnit.unit) _ (Measure.dirac false) _
    n0F n0X n0e n0_source
  obtain ⟨hAEM, -, -, -⟩ := key
  obtain ⟨g, hg, hEq⟩ := hAEM
  -- The section map into the product is measurable.
  have hmk : Measurable (fun η : Bool => (PUnit.unit, η)) :=
    Measurable.prodMk measurable_const measurable_id
  -- Hence `g` is constant along the section: the section has the indiscrete
  -- σ-algebra, so a measurable real function on it is constant.
  have hgconst : g (PUnit.unit, false) = g (PUnit.unit, true) := by
    have hsec : Measurable (fun η : Bool => g (PUnit.unit, η)) := hg.comp hmk
    have hpre : MeasurableSet
        ((fun η : Bool => g (PUnit.unit, η)) ⁻¹' {g (PUnit.unit, false)}) :=
      hsec (measurableSet_singleton _)
    have hpre' : @MeasurableSet Bool ⊥
        ((fun η : Bool => g (PUnit.unit, η)) ⁻¹' {g (PUnit.unit, false)}) := hpre
    rcases MeasurableSpace.measurableSet_bot_iff.mp hpre' with h0 | h0
    · exfalso
      have hmem : false ∈
          (fun η : Bool => g (PUnit.unit, η)) ⁻¹' {g (PUnit.unit, false)} :=
        Set.mem_singleton _
      rw [h0] at hmem
      exact Set.notMem_empty _ hmem
    · have hmem : true ∈
          (fun η : Bool => g (PUnit.unit, η)) ⁻¹' {g (PUnit.unit, false)} := by
        rw [h0]
        exact Set.mem_univ _
      exact (Set.mem_singleton_iff.1 hmem).symm
  -- The disagreement set is nonempty.
  have hDne : {p : PUnit × Bool | B1.expMaximum n0X n0e p ≠ g p}.Nonempty := by
    by_cases hcase : g (PUnit.unit, false) = 0
    · refine ⟨(PUnit.unit, true), ?_⟩
      have hgt : g (PUnit.unit, true) = 0 := hgconst ▸ hcase
      show B1.expMaximum n0X n0e (PUnit.unit, true) ≠ g (PUnit.unit, true)
      rw [n0_expMax_true, hgt]
      exact one_ne_zero
    · refine ⟨(PUnit.unit, false), ?_⟩
      show B1.expMaximum n0X n0e (PUnit.unit, false) ≠ g (PUnit.unit, false)
      rw [n0_expMax_false]
      exact fun h => hcase h.symm
  -- Every nonempty set has product measure `1`, so the disagreement set
  -- cannot be null, contradicting the a.e. equality.
  have hD : (Measure.dirac PUnit.unit).prod (Measure.dirac false)
      {p : PUnit × Bool | B1.expMaximum n0X n0e p ≠ g p} ≠ 0 := by
    have h1 : (Measure.dirac PUnit.unit).prod (Measure.dirac false)
        {p : PUnit × Bool | B1.expMaximum n0X n0e p ≠ g p} = 1 := by
      rw [MeasureTheory.measure_eq_iInf]
      apply le_antisymm
      · calc (⨅ t, ⨅ _ : {p : PUnit × Bool | B1.expMaximum n0X n0e p ≠ g p} ⊆ t,
              ⨅ _ : MeasurableSet t,
              (Measure.dirac PUnit.unit).prod (Measure.dirac false) t)
            ≤ (⨅ _ : {p : PUnit × Bool | B1.expMaximum n0X n0e p ≠ g p} ⊆ Set.univ,
              ⨅ _ : MeasurableSet Set.univ,
              (Measure.dirac PUnit.unit).prod (Measure.dirac false) Set.univ) :=
            iInf_le _ _
          _ ≤ (⨅ _ : MeasurableSet Set.univ,
              (Measure.dirac PUnit.unit).prod (Measure.dirac false) Set.univ) :=
            iInf_le _ (Set.subset_univ _)
          _ ≤ (Measure.dirac PUnit.unit).prod (Measure.dirac false) Set.univ :=
            iInf_le _ MeasurableSet.univ
          _ = 1 := measure_univ
      · apply le_iInf
        intro t
        apply le_iInf
        intro hsub
        apply le_iInf
        intro ht
        have ht0 : MeasurableSet ((fun η : Bool => (PUnit.unit, η)) ⁻¹' t) :=
          hmk ht
        have ht0' : @MeasurableSet Bool ⊥
            ((fun η : Bool => (PUnit.unit, η)) ⁻¹' t) := ht0
        rcases MeasurableSpace.measurableSet_bot_iff.mp ht0' with h0 | h0
        · exfalso
          obtain ⟨p, hp⟩ := hDne
          have hp' : p ∈ t := hsub hp
          have hmem : p.2 ∈ (fun η : Bool => (PUnit.unit, η)) ⁻¹' t := by
            have e : p = (PUnit.unit, p.2) := by
              rw [← Prod.eta p, Subsingleton.elim p.1 PUnit.unit]
            rw [e] at hp'
            exact hp'
          rw [h0] at hmem
          exact Set.notMem_empty _ hmem
        · have htU : t = Set.univ := by
            apply Set.eq_univ_of_forall
            intro p
            have hmem : p.2 ∈ (fun η : Bool => (PUnit.unit, η)) ⁻¹' t := by
              rw [h0]
              exact Set.mem_univ _
            have e : p = (PUnit.unit, p.2) := by
              rw [← Prod.eta p, Subsingleton.elim p.1 PUnit.unit]
            rw [e]
            exact hmem
          rw [htU, measure_univ]
    rw [h1]
    exact one_ne_zero
  have hEq0 : (Measure.dirac PUnit.unit).prod (Measure.dirac false)
      {p : PUnit × Bool | B1.expMaximum n0X n0e p ≠ g p} = 0 :=
    MeasureTheory.ae_iff.1 hEq
  exact hD hEq0
