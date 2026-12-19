-- Prove2me | solution 1 for AxiomaticProportionality.lemma_9_witness_based_axioms
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:41:17.674086+00:00
-- url     : https://prove2.me/submissions/a207e2f2-4413-4e6a-9ff1-f9f429ee9c16

import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_e6.hex_ed.Def_AxiomaticProportionality_Witness

open AxiomaticProportionality

theorem solution (f : ProportionalityNotion) (w : WitnessFn)
    (hw : IsWitnessFunction f w) :
    IndependenceOfLosers f ∧ (CohesivenessBased f w → RobustnessToFullySatisfied f) := by
  classical
  constructor
  · intro I W hW c hc hk
    have hI := f.sel_committee I W hW
    let J := I.restrict (I.C.erase c) hk
    have hJ : J.IsCommittee W := by
      refine ⟨?_, hI.2⟩
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_sdiff.mp hc).2 (e ▸ hj), hI.1 hj⟩
    apply (hw.2.1 J W hJ).mpr
    apply Set.eq_empty_of_forall_notMem
    intro N hN
    have hr : J.relevant W N ⊆ I.C.erase c := by
      apply Finset.union_subset hJ.1
      exact Finset.biUnion_subset.mpr (fun i _ => J.A_subset i)
    have hem : J.LocallyEmbeds I N W N W := by
      refine ⟨rfl, hJ, hI, id, id, Set.bijOn_id _, Set.injOn_id _, ?_, by simp, ?_⟩
      · intro j hj
        rcases Finset.mem_union.mp hj with h|h
        · exact Finset.mem_union.mpr (.inl h)
        obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_inter.mp hji).1⟩))
      · intro j _ a ha
        exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h, hr ha⟩⟩
    have hx := hw.2.2 J I W W N N rfl hN hem
    rw [(hw.2.1 I W hI).mp hW] at hx
    exact hx
  · intro hc I W hW A' hA' hchange
    let J := I.withProfile A' hA'
    have hI := f.sel_committee I W hW
    have hJ : J.IsCommittee W := hI
    by_contra hn
    have hwne := mt (hw.2.1 J W hJ).mpr hn
    obtain ⟨N, hN⟩ := Set.nonempty_iff_ne_empty.mpr hwne
    obtain ⟨c, hcommon⟩ := hc.2 J W hJ hn N hN
    have hall (i : Fin I.n) (hi : i ∈ N) : A' i = I.A i := by
      rcases hchange i with he|hsub
      · exact he
      · obtain ⟨hci,hcw⟩ := Finset.mem_sdiff.mp (hcommon i hi)
        exact False.elim (hcw (Finset.mem_inter.mp (hsub hci)).2)
    have hem : J.LocallyEmbeds I N W N W := by
      refine ⟨rfl, hJ, hI, id, id, Set.bijOn_id _, Set.injOn_id _, ?_, by simp, ?_⟩
      · intro j hj
        rcases Finset.mem_union.mp hj with h|h
        · exact Finset.mem_union.mpr (.inl h)
        obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp h
        change j ∈ A' i at hji
        rw [hall i hi] at hji
        exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i, hi, hji⟩))
      · intro j hj a _
        change a ∈ A' j ↔ a ∈ I.A j
        rw [hall j hj]
    have hx := hw.2.2 J I W W N N rfl hN hem
    rw [(hw.2.1 I W hI).mp hW] at hx
    exact hx
