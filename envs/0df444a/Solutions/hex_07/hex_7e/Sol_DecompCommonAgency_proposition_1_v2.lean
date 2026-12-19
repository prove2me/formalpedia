-- Prove2me | solution 1 for DecompCommonAgency.proposition_1_v2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:11.826618+00:00
-- url     : https://prove2.me/submissions/d3703b73-8702-4880-bcc5-9a403fd52427

import Mathlib
import Definitions.hex_fa.hex_b7.Def_DecompCommonAgency_Model_v2

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem solution {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [∀ i, T1Space (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hopt : MutuallyP1Optimal m φ) (hupr : UPR m φ)
    (hind : ∀ (i : ι) (oi : O i) (t : T), ∃ v : ℝ,
      IsIndirectValue m (rangeProfile m.type_nonempty φ) i oi t v) :
    ∃ σ : AgentStrategy ι T O, IsPBE_v2 m (rangeProfile m.type_nonempty φ) σ := by
  classical
  let R := rangeProfile m.type_nonempty φ
  have hR : MenuWellPosed m R := by
    intro t
    obtain ⟨o, ho, hm, _⟩ := hupr t
    exact ⟨o, ho, hm⟩
  have select (M : MenuProfile ι O) (t : T) : ∃ o,
      (MenuWellPosed m M → InMenuProfile M o ∧ ∀ p, InMenuProfile M p →
        m.agentUtility p t ≤ m.agentUtility o t) ∧
      (M = R → ∀ i, m.principalUtility i (o i) t = m.principalUtility i (φ i t) t) := by
    by_cases he : M = R
    · subst M
      obtain ⟨o, ho, hm, hu⟩ := hupr t
      exact ⟨o, fun _ => ⟨ho, hm⟩, fun _ => hu⟩
    by_cases hw : MenuWellPosed m M
    · obtain ⟨o, ho⟩ := hw t
      exact ⟨o, fun _ => ho, fun h => (he h).elim⟩
    · exact ⟨fun i => φ i t, fun h => (hw h).elim, fun h => (he h).elim⟩
  choose c hc using select
  let σ : AgentStrategy ι T O := fun M t => Measure.dirac (c M t)
  have pay (M : MenuProfile ι O) (i : ι) (t : T) :
      payoffAt m σ M i t = m.principalUtility i (c M t i) t := integral_dirac _ _
  refine ⟨σ, hR, ?_, ?_⟩
  · intro M hw t
    refine ⟨measure_univ, ⟨c M t, ?_⟩, ?_⟩
    · refine (Measure.mem_support_iff_forall _).2 ?_
      intro U hU
      simp [σ, mem_of_mem_nhds hU]
    · intro o ho
      have he : o = c M t := Measure.support_subset_of_isClosed
        (isClosed_singleton (x := c M t)) (by simp [σ, ae_dirac_eq]) ho
      exact he.symm ▸ (hc M t).1 hw
  · intro i
    have eqPay : (fun t => payoffAt m σ R i t) =
        (fun t => m.principalUtility i (φ i t) t) :=
      funext fun t => (pay R i t).trans ((hc R t).2 rfl i)
    refine ⟨⟨fun t => integrable_dirac (by simp), ?_⟩, ?_⟩
    · rw [eqPay]
      exact (hopt i).2.1
    intro Mi hw hi
    let M := replaceMenu R i Mi
    let ψ : T → O i := fun t => c M t i
    have devPay : (fun t => payoffAt m σ M i t) =
        (fun t => m.principalUtility i (ψ t) t) := funext (pay M i)
    have hf : P1Feasible m i R ψ := by
      intro t t'
      obtain ⟨ho, hm⟩ := (hc M t).1 hw
      have inside (s : T) (p : OutcomeProfile ι O) (hp : RivalCompletion R i (ψ s) p) :
          InMenuProfile M p := by
        intro j
        by_cases he : j = i
        · subst j
          rw [hp.1]
          exact ((hc M s).1 hw).1 i
        · simpa [M, replaceMenu, he] using hp.2 j he
      obtain ⟨v, hv⟩ := hind i (ψ t') t
      refine ⟨m.agentUtility (c M t) t, v, ⟨c M t, ⟨rfl, ?_⟩, rfl, ?_⟩, hv, ?_⟩
      · intro j hj
        simpa [M, replaceMenu, hj] using ho j
      · exact fun p hp => hm p (inside t p hp)
      · obtain ⟨p, hp, rfl, _⟩ := hv
        exact hm p (inside t' p hp)
    have hi' : Integrable (fun t => m.principalUtility i (ψ t) t) m.prior :=
      devPay ▸ hi.2
    change (∫ t, payoffAt m σ M i t ∂m.prior) ≤ ∫ t, payoffAt m σ R i t ∂m.prior
    rw [eqPay, devPay]
    exact (hopt i).2.2 ψ hf hi'
