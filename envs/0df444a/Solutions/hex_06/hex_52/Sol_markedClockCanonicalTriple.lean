-- Prove2me | solution 1 for markedClockCanonicalTriple
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:51:49.973197+00:00
-- url     : https://prove2.me/submissions/25cf3b74-7d2c-4715-a5b3-cc5246d8041c

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_4d.hex_62.Thm_AvramDividend_Classical_piPathMeasure_eq_of_finite_cylinder_masses
import Theorems.hex_7d.hex_82.Thm_Kyprianou_Ch03_strongMarkovCountableFibreMeasurableV1
import Theorems.hex_08.hex_90.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependenceWithExp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Process.Stopping
import Theorems.hex_cb.hex_65.Thm_Kyprianou_Ch03_strongMarkovFiniteStoppedEventMeasV1
import Theorems.hex_88.hex_95.Thm_Kyprianou_Ch03_strongMarkovCountableFibreFactorV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Theorems.hex_0c.hex_23.Thm_Kyprianou_Ch03_strongMarkovFiniteVectorLawLimitV1
import Theorems.hex_a4.hex_f3.Thm_AvramDividend_Classical_scaled_piPathMeasure_eq_of_finite_pushforwards
import Theorems.hex_6f.hex_f8.Thm_Kyprianou_Ch03_strongMarkovExtendedUpperGridV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Theorems.hex_55.hex_14.Thm_MeasureTheory_AnalyticSet_nullMeasurableSet
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Function.Floor
import Theorems.hex_b0.hex_df.Thm_Kyprianou_Ch06_Bridges_runningMaximumTranslationAtContactV2
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.NNReal.Basic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Theorems.hex_98.hex_c2.Thm_markedClockCountableRunningMaximum
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
theorem solution
    (ν : Measure (Sum NNReal Nat → ℝ)) [IsFiniteMeasure ν] :
    ∃ O : (Sum NNReal Nat → ℝ) → (NNReal → ℝ × ℝ × NNReal), Measurable O ∧
      ∀ᵐ p ∂ν,
        let x : NNReal → ℝ := fun t => p (.inl t)
        let S : NNReal → Set NNReal := fun t => {u | 0 < u ∧ u ≤ t ∧ x u = sSup (x '' Set.Icc 0 u)}
        (∀ t, ContinuousWithinAt x (Set.Ici t) t) →
        (∀ t, BddAbove (x '' Set.Icc 0 t)) →
        (∀ t, (S t).Finite) →
        (∀ t, ∀ᶠ u in nhdsWithin t (Set.Ici t), (S u).ncard = (S t).ncard) →
        ∀ t, O p t = (x t, sSup (x '' Set.Icc 0 t) - x t,
          ∑ i ∈ Finset.range (S t).ncard, (p (.inr i)).toNNReal) := by
  have markedClockContactEqualityProjection
      {C : Type} [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C]
      (ν : Measure C) [IsFiniteMeasure ν] (E : C × NNReal → ℝ) (hE : Measurable E)
      (M : C × NNReal → ℝ) (hM : Measurable M) (q : NNReal) (n : Nat) :
      NullMeasurableSet {p : C | ∃ u : Fin n → NNReal, Function.Injective u ∧
        ∀ i, 0 < u i ∧ u i ≤ q ∧
          E (p,u i) = M (p,u i)} ν := by
    let S : Set (C × (Fin n → NNReal)) := {w | Function.Injective w.2 ∧
      ∀ i, 0 < w.2 i ∧ w.2 i ≤ q ∧
        E (w.1,w.2 i) = M (w.1,w.2 i)}
    have hU (i : Fin n) : Measurable (fun w : C × (Fin n → NNReal) => w.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hEval (i : Fin n) : Measurable (fun w : C × (Fin n → NNReal) => E (w.1, w.2 i)) :=
      hE.comp (measurable_fst.prodMk (hU i))
    have hMax (i : Fin n) : Measurable (fun w : C × (Fin n → NNReal) => M (w.1,w.2 i)) :=
      hM.comp (measurable_fst.prodMk (hU i))
    have hInj : MeasurableSet {w : C × (Fin n → NNReal) | Function.Injective w.2} := by
      have he : {w : C × (Fin n → NNReal) | Function.Injective w.2} =
          ⋂ i : Fin n, ⋂ j : Fin n, {w | w.2 i = w.2 j → i = j} := by
        ext w
        simp [Set.mem_iInter, Function.Injective]
      rw [he]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      by_cases hij : i = j
      · simp [hij]
      · have he' : {w : C × (Fin n → NNReal) | w.2 i = w.2 j → i = j} =
            {w | w.2 i = w.2 j}ᶜ := by
          ext w
          simp [hij]
        rw [he']
        exact (measurableSet_eq_fun (hU i) (hU j)).compl
    have hSm : MeasurableSet S := by
      have he : S = {w | Function.Injective w.2} ∩
          ⋂ i : Fin n, ({w | 0 < w.2 i} ∩ ({w | w.2 i ≤ q} ∩
            {w | E (w.1,w.2 i) = M (w.1,w.2 i)})) := by
        ext w
        simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [he]
      exact hInj.inter (MeasurableSet.iInter fun i =>
        (measurableSet_lt measurable_const (hU i)).inter
          ((measurableSet_le (hU i) measurable_const).inter (measurableSet_eq_fun (hEval i) (hMax i))))
    have hS : AnalyticSet (Prod.fst '' S) := hSm.analyticSet_image measurable_fst
    have he : Prod.fst '' S =
        {p : C | ∃ u : Fin n → NNReal, Function.Injective u ∧
          ∀ i, 0 < u i ∧ u i ≤ q ∧ E (p,u i) = M (p,u i)} := by
      ext p
      constructor
      · rintro ⟨⟨p',u⟩, hu, rfl⟩
        exact ⟨u, hu⟩
      · rintro ⟨u,hu⟩
        exact ⟨(p,u),hu,rfl⟩
    rw [← he]
    exact hS.nullMeasurableSet ν
  have markedClockFiniteContactThreshold
      {A : Type} (S : Set A) (hS : S.Finite) (n : Nat) :
      (∃ u : Fin n → A, Function.Injective u ∧ ∀ i, u i ∈ S) ↔ n ≤ S.ncard := by
    classical
    letI : Fintype S := hS.fintype
    have hCard : Fintype.card S = S.ncard :=
      (Nat.card_eq_fintype_card (α := S)).symm.trans (Nat.card_coe_set_eq S)
    constructor
    · rintro ⟨u, hu, hmem⟩
      rw [← hCard, ← Fintype.card_fin n]
      exact Fintype.card_le_of_injective (fun i => (⟨u i, hmem i⟩ : S))
        (fun i j hij => hu (congrArg Subtype.val hij))
    · intro hn
      let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
      let k : Fin n → Fin (Fintype.card S) := Fin.castLE (hCard.symm ▸ hn)
      refine ⟨fun i => (e (k i)).val, ?_, fun i => (e (k i)).property⟩
      intro i j hij
      exact (Fin.castLE_injective (hCard.symm ▸ hn)) (e.injective (Subtype.ext hij))
  have markedClockMeasurableCountFromThresholds
      {C : Type} [MeasurableSpace C] (ν : Measure C)
      (R : Nat → Set C) (hR : ∀ n, NullMeasurableSet (R n) ν) :
      ∃ k : C → Nat, Measurable k ∧
        ∀ᵐ p ∂ν, ∀ m : Nat, (∀ n, p ∈ R n ↔ n ≤ m) → k p = m := by
    classical
    let S (n : Nat) : Set C := toMeasurable ν (R n)
    have hS (n : Nat) : MeasurableSet (S n) := measurableSet_toMeasurable _ _
    have hEq : ∀ᵐ p ∂ν, ∀ n, (p ∈ S n ↔ p ∈ R n) := by
      apply ae_all_iff.mpr
      intro n
      filter_upwards [(hR n).toMeasurable_ae_eq] with p hp
      exact Iff.of_eq hp
    let k₀ : Nat → C → Nat := fun n p => ∑ i ∈ Finset.range n, if p ∈ S (i+1) then 1 else 0
    have hk₀ (n : Nat) : Measurable (k₀ n) := by
      apply Finset.measurable_sum
      intro i _
      exact measurable_const.piecewise (hS (i+1)) measurable_const
    let k : C → Nat := fun p => limsup (fun n => k₀ n p) atTop
    refine ⟨k, Measurable.limsup hk₀, ?_⟩
    filter_upwards [hEq] with p hp m hm
    have hPt : ∀ᶠ n : Nat in atTop, k₀ n p = m := by
      filter_upwards [eventually_ge_atTop m] with n hn
      have he (i : Nat) : p ∈ S (i + 1) ↔ i + 1 ≤ m := (hp _).trans (hm _)
      simp only [k₀, he]
      have hF : (Finset.range n).filter (fun i => i + 1 ≤ m) = Finset.range m := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      calc
        (∑ i ∈ Finset.range n, if i + 1 ≤ m then 1 else 0) =
            ∑ i ∈ (Finset.range n).filter (fun i => i + 1 ≤ m), (1 : Nat) := by
              rw [Finset.sum_filter]
        _ = m := by rw [hF]; simp
    change (fun n => k₀ n p) =ᶠ[atTop] (fun _ => m) at hPt
    exact (Tendsto.congr' hPt.symm tendsto_const_nhds).limsup_eq
  classical
  obtain ⟨D,hD,E,hE,hEval⟩ := markedClockCountableRightEvaluation
  letI : Countable D := hD.to_subtype
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq (α := NNReal)
  let d : Nat → NNReal := fun n => Nat.casesOn n 0 a
  have hd : DenseRange d := ha.mono fun y hy => by
    obtain ⟨j,hj⟩ := hy
    exact ⟨j+1,hj⟩
  obtain ⟨M,hM,hMax⟩ := markedClockCountableRunningMaximum D E hE hEval d hd rfl
  let r : (Sum NNReal Nat → ℝ) → (D → ℝ) := fun p t => p (.inl t.val)
  have hr : Measurable r := measurable_pi_lambda _ fun t => measurable_pi_apply (Sum.inl t.val : Sum NNReal Nat)
  let ρ := Measure.map r ν
  let R (q : NNReal) (n : Nat) : Set (D → ℝ) :=
    {p | ∃ u : Fin n → NNReal, Function.Injective u ∧
      ∀ i, 0 < u i ∧ u i ≤ q ∧ E (p,u i) = M (p,u i)}
  have hR (q : NNReal) (n : Nat) : NullMeasurableSet (R q n) ρ :=
    markedClockContactEqualityProjection ρ E hE M hM q n
  have hk (p : D) := markedClockMeasurableCountFromThresholds ρ (R p.val) (hR p.val)
  choose K hKm hKe using hk
  have hGood : ∀ᵐ p ∂ν, ∀ t : D, ∀ m, (∀ n, r p ∈ R t.val n ↔ n ≤ m) → K t (r p) = m :=
    ae_of_ae_map hr.aemeasurable (ae_all_iff.mpr hKe)
  let N : (Sum NNReal Nat → ℝ) → NNReal → Nat :=
    fun p t => Nat.floor (E ((fun q : D => (K q (r p) : ℝ)),t))
  have hN (t : NNReal) : Measurable (fun p => N p t) :=
    (hE.comp ((measurable_pi_lambda _ fun q => (measurable_of_countable
      (f := fun n : Nat => (n : ℝ))).comp ((hKm q).comp hr)).prodMk measurable_const)).nat_floor
  let O : (Sum NNReal Nat → ℝ) → (NNReal → ℝ × ℝ × NNReal) :=
    fun p t => (p (.inl t), M (r p,t) - p (.inl t),
      ∑ i ∈ Finset.range (N p t), (p (.inr i)).toNNReal)
  have hO : Measurable O := by
    apply measurable_pi_lambda
    intro t
    refine (measurable_pi_apply (Sum.inl t : Sum NNReal Nat)).prodMk
      (((hM.comp (hr.prodMk measurable_const)).sub (measurable_pi_apply (Sum.inl t : Sum NNReal Nat))).prodMk ?_)
    apply Kyprianou.Ch03.strongMarkovCountableFibreMeasurableV1 (fun p => N p t)
      (Set.to_countable _) (fun n => hN t (measurableSet_singleton n))
      (fun n p => ∑ i ∈ Finset.range n, (p (.inr i)).toNNReal)
    intro n
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply (Sum.inr i : Sum NNReal Nat)).real_toNNReal
  refine ⟨O,hO,?_⟩
  filter_upwards [hGood] with p hp
  dsimp only
  intro hx hb hf hright t
  let x : NNReal → ℝ := fun t => p (.inl t)
  let S : NNReal → Set NNReal := fun t => {u | 0 < u ∧ u ≤ t ∧ x u = sSup (x '' Set.Icc 0 u)}
  have hN₀ (u : NNReal) : E (r p,u) = x u := hEval x hx u
  have hM₀ (u : NNReal) : M (r p,u) = sSup (x '' Set.Icc 0 u) := hMax x hx u (hb u)
  have hCode : (fun q : D => (K q (r p) : ℝ)) = (fun q : D => ((S q.val).ncard : ℝ)) := by
    funext q
    congr 1
    apply hp q
    intro n
    have h : (r p ∈ R q.val n) ↔
        (∃ u : Fin n → NNReal, Function.Injective u ∧ ∀ i, u i ∈ S q.val) := by
      simp only [R, Set.mem_ofPred_eq, S, hN₀, hM₀]
    exact h.trans (markedClockFiniteContactThreshold (S q.val) (hf q.val) n)
  have hCont : ∀ u, ContinuousWithinAt (fun v => ((S v).ncard : ℝ)) (Set.Ici u) u := by
    intro u
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hright u] with v hv
    exact congrArg (fun n : Nat => (n : ℝ)) hv.symm
  have hCount : N p t = (S t).ncard := by
    simp only [N,hCode,hEval _ hCont,Nat.floor_natCast]
  simp only [O,hM₀,hCount,x,S]
