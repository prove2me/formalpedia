-- Prove2me | solution 1 for nullMeasurableSectionEncardThresholdV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:05:53.955215+00:00
-- url     : https://prove2.me/submissions/7dc538a1-185d-43f8-b557-1bdaaeea8648

import Theorems.hex_6b.hex_ef.Thm_MeasurableSet_nullMeasurableSet_snd
import Mathlib.Data.Set.Card
open MeasureTheory Set Function
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {T Ω : Type} [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (D : Set (T × Ω)) (hD : MeasurableSet D) (n : ℕ) :
    NullMeasurableSet {w : Ω | (n : ENat) ≤ {t : T | (t,w) ∈ D}.encard} P := by
  classical
  let A : Set ((Fin n → T) × Ω) := {q | Function.Injective q.1 ∧ ∀ i : Fin n, (q.1 i,q.2) ∈ D}
  have hE (i : Fin n) : Measurable (fun q : (Fin n → T) × Ω => (q.1 i, q.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have hinj : MeasurableSet {q : (Fin n → T) × Ω | Function.Injective q.1} := by
    have heq : {q : (Fin n → T) × Ω | Function.Injective q.1} =
        ⋂ i : Fin n, ⋂ j : Fin n, {q | i ≠ j → q.1 i ≠ q.1 j} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j hne e => hne (h e), fun h i j e => by
        by_contra hne
        exact h i j hne e⟩
    rw [heq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have hm : MeasurableSet {q : (Fin n → T) × Ω | q.1 i = q.1 j} :=
        measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_fst)
      simpa only [hij, ne_eq, not_false_eq_true, true_implies] using
        (show MeasurableSet {q : (Fin n → T) × Ω | ¬ q.1 i = q.1 j} from hm.compl)
  have hA : MeasurableSet A := by
    have heq : A = {q : (Fin n → T) × Ω | Function.Injective q.1} ∩
        ⋂ i : Fin n, (fun q : (Fin n → T) × Ω => (q.1 i,q.2)) ⁻¹' D := by
      ext q
      simp [A]
    rw [heq]
    exact hinj.inter (MeasurableSet.iInter fun i => hD.preimage (hE i))
  have heq : {w : Ω | (n : ENat) ≤ {t : T | (t,w) ∈ D}.encard} = Prod.snd '' A := by
    ext w
    constructor
    · intro hw
      obtain ⟨s,hs,hsc⟩ := Set.exists_subset_encard_eq hw
      have hfin : s.Finite := by
        by_contra hf
        have hins : s.Infinite := hf
        have he : s.encard = ⊤ := hins.encard_eq
        exact ENat.natCast_ne_top n (hsc.symm.trans he)
      letI : Fintype s := hfin.fintype
      have hc : Fintype.card s = n := by
        simpa only [Set.encard, ENat.card_eq_coe_fintype_card, ENat.natCast_inj] using hsc
      let e := (Fintype.equivFinOfCardEq hc).symm
      exact ⟨((fun i => (e i : T)), w), ⟨Subtype.val_injective.comp e.injective, fun i => hs (e i).property⟩, rfl⟩
    · rintro ⟨⟨f,v⟩,⟨hf,hD'⟩,rfl⟩
      let f' : Fin n → {t : T | (t,v) ∈ D} := fun i => ⟨f i,hD' i⟩
      have hf' : Function.Injective f' := fun i j h => hf (congrArg Subtype.val h)
      simpa only [Set.mem_ofPred_eq, Set.encard, ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
        ENat.card_le_card_of_injective hf'
  rw [heq]
  exact hA.nullMeasurableSet_snd P

