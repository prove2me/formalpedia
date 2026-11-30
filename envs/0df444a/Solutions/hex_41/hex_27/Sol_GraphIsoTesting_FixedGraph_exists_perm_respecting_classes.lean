-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.exists_perm_respecting_classes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:17:57.063593+00:00
-- url     : https://prove2.me/submissions/c7fc8d54-0c03-419c-9e4a-a68e00c7d102

import Mathlib
import Definitions.hex_87.hex_66.Def_GraphIsoTesting_FixedGraph_GraphModel

namespace GraphIsoTesting.FixedGraph

theorem REP_class_equiv {V C : Type} [Fintype V] [DecidableEq C]
    (c₁ c₂ : V → C) (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (hc : ∀ c : C, (Finset.univ.filter fun v => P v ∧ c₁ v = c).card =
      (Finset.univ.filter fun v => Q v ∧ c₂ v = c).card) :
    ∃ f : {v // P v} ≃ {w // Q w}, ∀ v, c₂ (f v).val = c₁ v.val := by
  classical
  have hfib : ∀ c : C, Nonempty ({x : {v // P v} // c₁ x.val = c} ≃ {x : {w // Q w} // c₂ x.val = c}) := by
    intro c
    refine Fintype.card_eq.mp ?_
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun v => c₁ v = c)),
      Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter Q (fun v => c₂ v = c)),
      Fintype.card_subtype, Fintype.card_subtype]
    exact hc c
  let g : ∀ c : C, {x : {v // P v} // c₁ x.val = c} ≃ {x : {w // Q w} // c₂ x.val = c} :=
    fun c => Classical.choice (hfib c)
  let f : {v // P v} ≃ {w // Q w} :=
    (Equiv.sigmaFiberEquiv (fun x : {v // P v} => c₁ x.val)).symm.trans
      ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv (fun x : {w // Q w} => c₂ x.val)))
  refine ⟨f, fun v => ?_⟩
  simp only [f, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact (g (c₁ v.val) ⟨v, rfl⟩).property

theorem REP_subtypeCongr_pos {α : Type} {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (e : { x // p x } ≃ { x // q x }) (f : { x // ¬p x } ≃ { x // ¬q x }) (a : α) (h : p a) :
    Equiv.subtypeCongr e f a = e ⟨a, h⟩ := by
  simp [Equiv.subtypeCongr, Equiv.sumCompl, h]

theorem REP_subtypeCongr_neg {α : Type} {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (e : { x // p x } ≃ { x // q x }) (f : { x // ¬p x } ≃ { x // ¬q x }) (a : α) (h : ¬ p a) :
    Equiv.subtypeCongr e f a = f ⟨a, h⟩ := by
  simp [Equiv.subtypeCongr, Equiv.sumCompl, h]

end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph

theorem solution {V C : Type} [Fintype V] [DecidableEq C]
    (c₁ c₂ : V → C)
    (hcard : ∀ c : C, (Finset.univ.filter fun v => c₁ v = c).card =
      (Finset.univ.filter fun v => c₂ v = c).card)
    (π : Equiv.Perm V) :
    ∃ μ : Equiv.Perm V, (∀ v, c₂ (μ v) = c₁ v) ∧
      ∀ v, c₂ (π v) = c₁ v → μ v = π v := by
  classical
  let D : V → Prop := fun v => c₂ (π v) = c₁ v
  let E : V → Prop := fun w => c₂ w = c₁ (π.symm w)
  have hDE : ∀ c : C, (Finset.univ.filter fun v => D v ∧ c₁ v = c).card =
      (Finset.univ.filter fun w => E w ∧ c₂ w = c).card := by
    intro c
    refine Finset.card_nbij' (fun v => π v) (fun w => π.symm w) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, D, E, Equiv.symm_apply_apply, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨hv.1, hv.1.trans hv.2⟩
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, D, E, Equiv.apply_symm_apply, Set.mem_ofPred_eq] at hw ⊢
      exact ⟨hw.1, hw.1.symm.trans hw.2⟩
    · intro v _; simp
    · intro w _; simp
  have hneg : ∀ c : C, (Finset.univ.filter fun v => ¬ D v ∧ c₁ v = c).card =
      (Finset.univ.filter fun w => ¬ E w ∧ c₂ w = c).card := by
    intro c
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun v => c₁ v = c) D
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun w => c₂ w = c) E
    simp only [Finset.filter_filter] at h1 h2
    have e1 : (Finset.univ.filter fun v => c₁ v = c ∧ D v) = Finset.univ.filter fun v => D v ∧ c₁ v = c := by
      ext; simp [and_comm]
    have e2 : (Finset.univ.filter fun v => c₁ v = c ∧ ¬ D v) = Finset.univ.filter fun v => ¬ D v ∧ c₁ v = c := by
      ext; simp [and_comm]
    have e3 : (Finset.univ.filter fun w => c₂ w = c ∧ E w) = Finset.univ.filter fun w => E w ∧ c₂ w = c := by
      ext; simp [and_comm]
    have e4 : (Finset.univ.filter fun w => c₂ w = c ∧ ¬ E w) = Finset.univ.filter fun w => ¬ E w ∧ c₂ w = c := by
      ext; simp [and_comm]
    rw [e1, e2] at h1; rw [e3, e4] at h2
    have := hcard c; have := hDE c; omega
  obtain ⟨f, hf⟩ := REP_class_equiv c₁ c₂ (fun v => ¬ D v) (fun w => ¬ E w) hneg
  let e : {v // D v} ≃ {w // E w} := π.subtypeEquiv (fun v => by simp [D, E])
  refine ⟨Equiv.subtypeCongr e f, fun v => ?_, fun v hv => ?_⟩
  · by_cases hv : D v
    · rw [REP_subtypeCongr_pos e f v hv]; exact hv
    · rw [REP_subtypeCongr_neg e f v hv]; exact hf ⟨v, hv⟩
  · rw [REP_subtypeCongr_pos e f v hv]; rfl
