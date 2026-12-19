-- Prove2me | solution 1 for DecompCommonAgency.proposition_12
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:06.709293+00:00
-- url     : https://prove2.me/submissions/a134fd91-a38b-4491-88df-7ff172481cfa

import Mathlib
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

private theorem uniformCounterexample : ¬ (∀ {ι : Type uι} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [(i : ι) → Nonempty (RivalProfile O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (i : ι) → ExtendedMechanism T O i)
    (hpure : IsPureAgentStrategy σ) (hoptimal : GeneralAgentOptimal G σ)
    (hiia : IIA1 σ)
    (hprogram : ∀ i,
      ExtendedIC G (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i (φstar i) ∧
      GeneralPayoffIntegrable G σ (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i ∧
      ∀ ψ : ExtendedMechanism T O i,
        ExtendedIC G (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i ψ →
        GeneralPayoffIntegrable G σ
          (replaceMenu (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i
            (extendedRangeMenu G.type_nonempty inferInstance ψ)) i →
        generalValue G σ
            (replaceMenu (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i
              (extendedRangeMenu G.type_nonempty inferInstance ψ)) i ≤
          generalValue G σ (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i),
    IsGeneralPBE G (fun i => extendedRangeMenu G.type_nonempty inferInstance (φstar i)) σ) := by
  classical
  intro h
  let I := PUnit.{uι+1}
  let T := ULift.{uT} Bool
  let A := ULift.{uO} Bool
  letI : MeasurableSpace T := ⊥
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let O : I → Type uO := fun _ => A
  let i : I := PUnit.unit
  let x : T := ⟨false⟩
  let y : T := ⟨true⟩
  let a : A := ⟨false⟩
  let b : A := ⟨true⟩
  let G : GeneralModel I T O := {
    prior := Measure.dirac x
    prior_probability := inferInstance
    type_nonempty := ⟨x⟩
    type_compact := isCompact_univ
    outcome_nonempty := fun _ => ⟨a⟩
    outcome_compact := fun _ => isCompact_univ
    agentUtility := fun _ _ => 0
    principalUtility := fun j o t => if o j = b ∧ t = y then -1 else 0 }
  let c (M : MenuProfile I O) : OutcomeProfile I O := fun j => if a ∈ M j then a else b
  have mem (M : MenuProfile I O) : InMenuProfile M (c M) := by
    intro j
    unfold c
    split
    · assumption
    · rename_i hn
      obtain ⟨⟨z⟩, hz⟩ := (M j).nonempty
      cases z
      · exact (hn hz).elim
      · exact hz
  let σ : AgentStrategy I T O := fun M _ => Measure.dirac (c M)
  have pureS : IsPureAgentStrategy σ := fun M _ => ⟨c M, rfl⟩
  have self (M : MenuProfile I O) (t : T) : c M ∈ (σ M t).support := by
    refine (Measure.mem_support_iff_forall _).2 ?_
    intro U hU
    rw [show σ M t = Measure.dirac (c M) from rfl,
      Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one
  have hopt : GeneralAgentOptimal G σ := by
    intro M t
    refine ⟨measure_univ, ⟨_, self M t⟩, ?_⟩
    intro o ho
    have he : o = c M := Measure.support_subset_of_isClosed
      (isClosed_singleton (x := c M)) (by simp [σ, ae_dirac_eq]) ho
    exact ⟨he.symm ▸ mem M, fun _ _ => le_rfl⟩
  have hIIA : IIA1 σ := by
    intro t M N hsub hs
    have hn : InMenuProfile N (c M) := hs (self M t)
    suffices c N = c M by rw [show σ N t = Measure.dirac (c N) from rfl, this]
    funext j
    by_cases hM : a ∈ M j
    · have hN : a ∈ N j := by simpa [c, hM] using hn j
      simp [c, hN, hM]
    · have hN : a ∉ N j := fun ha => hM (hsub j ha)
      simp [c, hN, hM]
  let φ : (j : I) → ExtendedMechanism T O j := fun _ _ _ => a
  let R : MenuProfile I O := fun j => extendedRangeMenu G.type_nonempty inferInstance (φ j)
  have ha (j : I) : a ∈ R j := ⟨x, fun _ => a, rfl⟩
  have pay (M : MenuProfile I O) (j : I) (t : T) : generalPayoffAt G σ M j t =
      if c M j = b ∧ t = y then -1 else 0 := integral_dirac _ _
  have hz (j : I) (t : T) : generalPayoffAt G σ R j t = 0 := by
    rw [pay]
    simp [c, ha, a, b]
    intro he
    cases he
  have hpb : IsGeneralPBE G R σ := by
    apply h G σ φ pureS hopt hIIA
    intro j
    have hv (t : T) : IsGeneralIndirectValue G R j a t 0 :=
      ⟨fun _ => a, ⟨rfl, fun k _ => ha k⟩, rfl, fun _ _ => le_rfl⟩
    refine ⟨fun t _ _ _ => ⟨0, 0, hv t, hv t, le_rfl⟩,
      ⟨fun _ => integrable_dirac (by simp), ?_⟩, ?_⟩
    · change Integrable (fun t => generalPayoffAt G σ R j t) G.prior
      simp [hz]
    · intro ψ _ _
      let M := replaceMenu R j (extendedRangeMenu G.type_nonempty inferInstance ψ)
      change generalValue G σ M j ≤ generalValue G σ R j
      unfold generalValue
      simp only [hz, integral_zero]
      apply integral_nonpos
      intro t
      rw [pay]
      split <;> norm_num
  let B : Menu A := ⟨{b}, singleton_nonempty b⟩
  let f := fun t => generalPayoffAt G σ (replaceMenu R i B) i t
  have hint : Integrable f (Measure.dirac x) := (hpb.2 i B).2.1.2
  obtain ⟨g, hg, he⟩ := hint.aemeasurable
  obtain ⟨d, rfl⟩ := eq_const_of_measurable_bot hg
  have heq (t : T) : f t = d := by
    have he' : Measure.dirac x = Measure.dirac t := by
      ext s hs
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp
    rw [he'] at he
    by_contra hne
    have h0 := ae_iff.mp he
    rw [Measure.dirac_apply_of_mem (a := t) hne] at h0
    exact one_ne_zero h0
  have hc : c (replaceMenu R i B) i = b := by
    have hm := mem (replaceMenu R i B) i
    rw [replaceMenu, Function.update_self] at hm
    exact hm
  have bad := (heq x).trans (heq y).symm
  simp [f, pay, hc, x, y] at bad
  cases bad

theorem solution : ¬ (∀ {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    {T : Type} {O : ι → Type}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [(i : ι) → Nonempty (RivalProfile O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (i : ι) → ExtendedMechanism T O i)
    (hpure : IsPureAgentStrategy σ) (hoptimal : GeneralAgentOptimal G σ)
    (hiia : IIA1 σ)
    (hprogram : ∀ i,
      ExtendedIC G (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i (φstar i) ∧
      GeneralPayoffIntegrable G σ (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i ∧
      ∀ ψ : ExtendedMechanism T O i,
        ExtendedIC G (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i ψ →
        GeneralPayoffIntegrable G σ
          (replaceMenu (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i
            (extendedRangeMenu G.type_nonempty inferInstance ψ)) i →
        generalValue G σ
            (replaceMenu (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i
              (extendedRangeMenu G.type_nonempty inferInstance ψ)) i ≤
          generalValue G σ (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i),
    IsGeneralPBE G (fun i => extendedRangeMenu G.type_nonempty inferInstance (φstar i)) σ) :=
  uniformCounterexample.{0, 0, 0}
