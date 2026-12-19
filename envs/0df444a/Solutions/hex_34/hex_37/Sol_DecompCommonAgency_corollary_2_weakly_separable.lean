-- Prove2me | solution 1 for DecompCommonAgency.corollary_2_weakly_separable
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:50:45.990021+00:00
-- url     : https://prove2.me/submissions/5cfb6ad7-1ecf-4b4c-8ac6-286ec3a62ad9

import Mathlib
import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

private theorem uniformCounterexample : ¬ (∀ {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hsep : WeaklySeparable m) (hopt : MutuallyP1Optimal m φ),
    ∃ σ : AgentStrategy ι T O, IsPBE m (rangeProfile m.type_nonempty φ) σ) := by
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
  let φ : (j : I) → X → O j := fun _ _ => a
  have hopt : MutuallyP1Optimal m φ := by
    intro j
    have hv (t : X) : IsIndirectValue m (rangeProfile m.type_nonempty φ) j a t 0 := by
      refine ⟨fun _ => a, ⟨rfl, fun _ _ => ⟨x, rfl⟩⟩, rfl, ?_⟩
      intro p hp
      have he : i = j := Subsingleton.elim _ _
      subst j
      change (p i).down.val ≤ 0
      rw [hp.1]
    refine ⟨fun t _ => ⟨0, 0, hv t, hv t, le_rfl⟩, ?_, ?_⟩
    · simp [m]
    · intro ψ _ _
      exact le_rfl
  have hw : WeaklySeparable m := by
    intro j t p q r s hp hq _ _ hl
    have he : i = j := Subsingleton.elim _ _
    subst j
    change (p i).down.val > (q i).down.val at hl
    rw [hp, hq] at hl
    exact hl
  obtain ⟨σ, hσ⟩ := h m φ hw hopt
  obtain ⟨_, ⟨o, ho⟩, hm⟩ := hσ.1 N x
  exact noMax o (hm o ho).1 (hm o ho).2

theorem solution : ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type} {O : ι → Type}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hsep : WeaklySeparable m) (hopt : MutuallyP1Optimal m φ),
    ∃ σ : AgentStrategy ι T O, IsPBE m (rangeProfile m.type_nonempty φ) σ) :=
  uniformCounterexample.{0, 0, 0}
