-- Prove2me | solution 1 for DecompCommonAgency.proposition_4
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:02.274419+00:00
-- url     : https://prove2.me/submissions/167ea009-cd34-492b-ad00-d32622313b31

import Mathlib
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

private theorem uniformCounterexample : ¬ (∀ {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [TopologicalSpace (Option (OutcomeProfile ι O))]
    [MeasurableSpace (Option (OutcomeProfile ι O))]
    (m : Model ι T O) (u : StaticPayoff ι O)
    (hstatic : ∀ i oi t, m.principalUtility i oi t = u i oi),
    (∀ (φ : (i : ι) → IntrinsicMechanism T (O i))
        (h : NonQuitRangesNonempty φ),
      (∀ i, P2IOptimal m u i (intrinsicRangeProfile φ h) (φ i)) →
      UPRI m u φ h →
      ∃ σ : IntrinsicAgentStrategy ι T O,
        IsIntrinsicPBE m u (intrinsicRangeProfile φ h) σ) ∧
    (∀ (outside : (i : ι) → O i) (φ : (i : ι) → T → O i),
      (∀ i, P2DOptimal m outside i (rangeProfile m.type_nonempty φ) (φ i)) →
      UPRD m outside φ →
      ∃ σ : AgentStrategy ι T O,
        IsDelegatedPBE m outside (rangeProfile m.type_nonempty φ) σ)) := by
  classical
  intro h
  let I := PUnit.{uι+1}
  let X := PUnit.{uT+1}
  let A := ULift.{uO} (Icc (0 : ℝ) 1)
  let O : I → Type uO := fun _ => A
  let i : I := PUnit.unit
  let x : X := PUnit.unit
  let a : A := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  let m : Model I X O := {
    prior := Measure.dirac x
    prior_probability := inferInstance
    type_nonempty := ⟨x⟩
    type_compact := isCompact_univ
    outcome_nonempty := fun _ => ⟨a⟩
    outcome_compact := fun _ => isCompact_univ
    agentUtility := fun o _ => (o i).down.val
    principalUtility := fun _ _ _ => 0 }
  let N : MenuProfile I O := fun _ => ⟨{b : A | b.down.val < 1}, ⟨a, (zero_lt_one : (0 : ℝ) < 1)⟩⟩
  have noMax (o : OutcomeProfile I O) (ho : InMenuProfile N o)
      (hm : ∀ p, InMenuProfile N p → m.agentUtility p x ≤ m.agentUtility o x) : False := by
    have hlt : (o i).down.val < 1 := ho i
    obtain ⟨r, hr, hr'⟩ := exists_between hlt
    let b : A := ⟨⟨r, (o i).down.property.1.trans hr.le, hr'.le⟩⟩
    exact hr.not_ge (hm (fun _ => b) fun _ => hr')
  letI : TopologicalSpace (Option (OutcomeProfile I O)) := ⊥
  letI : MeasurableSpace (Option (OutcomeProfile I O)) := ⊤
  let u : StaticPayoff I O := fun _ _ => 0
  let φ : (j : I) → IntrinsicMechanism X (O j) := fun _ _ => some a
  have hn : NonQuitRangesNonempty φ := fun _ => ⟨a, x, rfl⟩
  have hopt : ∀ j, P2IOptimal m u j (intrinsicRangeProfile φ hn) (φ j) := by
    intro j
    have hv (t : X) : IsIndirectValue m (intrinsicRangeProfile φ hn) j a t 0 := by
      refine ⟨fun _ => a, ⟨rfl, fun _ _ => ⟨x, rfl⟩⟩, rfl, ?_⟩
      intro p hp
      have he : i = j := Subsingleton.elim _ _
      subst j
      change (p i).down.val ≤ 0
      rw [hp.1]
    refine ⟨fun t _ => ⟨0, 0, hv t, hv t, le_rfl, le_rfl⟩, ?_, ?_⟩
    · simp [φ, u, intrinsicPayoff]
    · intro ψ _ _
      have hz (t : X) : intrinsicPayoff (u j) (ψ t) = 0 := by cases ψ t <;> rfl
      simp only [p2iValue, hz]
      simp [φ, u, intrinsicPayoff]
  have hu : UPRI m u φ hn := by
    intro t
    refine Or.inr ⟨fun _ => a, fun _ => ⟨x, rfl⟩, le_rfl, ?_, fun _ => rfl⟩
    intro p hp
    obtain ⟨s, he⟩ := hp i
    have he' : a = p i := Option.some.inj he
    change (p i).down.val ≤ 0
    rw [← he']
  obtain ⟨σ, hσ⟩ := (h m u (fun _ _ _ => rfl)).1 φ hn hopt hu
  rcases hσ.1 N x with ⟨_, _, ⟨o, ho, _, hm⟩, _⟩ | ⟨hn, _⟩
  · exact noMax o ho hm
  · exact lt_irrefl (0 : ℝ) (hn (fun _ => a) (fun _ => (zero_lt_one : (0 : ℝ) < 1)))

theorem solution : ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type} {O : ι → Type}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [TopologicalSpace (Option (OutcomeProfile ι O))]
    [MeasurableSpace (Option (OutcomeProfile ι O))]
    (m : Model ι T O) (u : StaticPayoff ι O)
    (hstatic : ∀ i oi t, m.principalUtility i oi t = u i oi),
    (∀ (φ : (i : ι) → IntrinsicMechanism T (O i))
        (h : NonQuitRangesNonempty φ),
      (∀ i, P2IOptimal m u i (intrinsicRangeProfile φ h) (φ i)) →
      UPRI m u φ h →
      ∃ σ : IntrinsicAgentStrategy ι T O,
        IsIntrinsicPBE m u (intrinsicRangeProfile φ h) σ) ∧
    (∀ (outside : (i : ι) → O i) (φ : (i : ι) → T → O i),
      (∀ i, P2DOptimal m outside i (rangeProfile m.type_nonempty φ) (φ i)) →
      UPRD m outside φ →
      ∃ σ : AgentStrategy ι T O,
        IsDelegatedPBE m outside (rangeProfile m.type_nonempty φ) σ)) :=
  uniformCounterexample.{0, 0, 0}
