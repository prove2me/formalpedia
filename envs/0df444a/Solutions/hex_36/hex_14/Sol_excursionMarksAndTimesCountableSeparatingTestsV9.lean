-- Prove2me | solution 1 for excursionMarksAndTimesCountableSeparatingTestsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:59:16.971978+00:00
-- url     : https://prove2.me/submissions/40fc7bcc-4e6b-4958-8f5d-a928dc350904

import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution :
    ∃ C : Nat → Set (NNReal × ExcursionMarkV2), (∀ i, MeasurableSet (C i)) ∧
      ∀ a b : NNReal × ExcursionMarkV2, (∀ i, a ∈ C i ↔ b ∈ C i) → a = b := by
  obtain ⟨D,hD,F,hF,hEval⟩ := markedClockCountableRightEvaluation
  letI : Countable D := hD.to_subtype
  have hPathMeas (t : NNReal) : Measurable (fun z : ExcursionMarkV2 => z.val.1 t) := by
    letI : MeasurableSpace (Option NNReal) := Kyprianou.Ch06.instMeasurableOptionExcursionV2
    exact (measurable_pi_apply t).comp (measurable_fst.comp measurable_subtype_coe)
  let obs (i : Option D) (z : NNReal × ExcursionMarkV2) : ℝ :=
    match i with
    | none => (z.1 : ℝ)
    | some t => z.2.val.1 t.val
  have hm (i : Option D) : Measurable (obs i) := by
    cases i
    · exact measurable_fst.coe_nnreal_real
    · exact (hPathMeas _).comp measurable_snd
  obtain ⟨u,hu⟩ := exists_surjective_nat (Option D × ℚ)
  let C (k : Nat) : Set (NNReal × ExcursionMarkV2) := {z | obs (u k).1 z ≤ ((u k).2 : ℝ)}
  refine ⟨C,fun i => measurableSet_le (hm _) measurable_const,?_⟩
  intro a b he
  have hObs (i : Option D) : obs i a = obs i b := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      obtain ⟨k,hk⟩ := hu (i,q)
      have hK := he k
      change (obs (u k).1 a ≤ ((u k).2 : ℝ)) ↔ obs (u k).1 b ≤ ((u k).2 : ℝ) at hK
      rw [hk] at hK
      exact hq'.not_ge (hK.mpr hq.le)
    · by_contra! h
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      obtain ⟨k,hk⟩ := hu (i,q)
      have hK := he k
      change (obs (u k).1 a ≤ ((u k).2 : ℝ)) ↔ obs (u k).1 b ≤ ((u k).2 : ℝ) at hK
      rw [hk] at hK
      exact hq'.not_ge (hK.mp hq.le)
  have ht : a.1 = b.1 := NNReal.eq (hObs none)
  have hp : a.2.val.1 = b.2.val.1 := by
    have hd : (fun t : D => a.2.val.1 t) = fun t : D => b.2.val.1 t := by
      funext t
      exact hObs (some t)
    funext t
    rw [← hEval (a.2.val.1) a.2.property.2.2.1 t,
      ← hEval (b.2.val.1) b.2.property.2.2.1 t,hd]
  have hlAux (x y : ExcursionMarkV2) (hpath : x.val.1 = y.val.1) :
      x.val.2.1 ≤ y.val.2.1 := by
    by_contra! h
    have hnt : y.val.2.1 ≠ ⊤ := ne_of_lt (h.trans_le le_top)
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hnt
    have hs0 : 0 < s := WithTop.coe_lt_coe.mp (hs ▸ y.property.1)
    have hneg : x.val.1 s < 0 := x.property.2.1 s hs0 (hs.symm ▸ h)
    have hnon := y.property.2.2.2.2.2
    rw [if_neg hnt] at hnon
    have hnon' : 0 ≤ y.val.1 s := by
      have he := hnon.1
      rw [← hs,WithTop.untopD_coe] at he
      exact he
    rw [hpath] at hneg
    exact hneg.not_ge hnon'
  have hl : a.2.val.2.1 = b.2.val.2.1 :=
    le_antisymm (hlAux a.2 b.2 hp) (hlAux b.2 a.2 hp.symm)
  have hDepth : a.2.val.2.2.1 = b.2.val.2.2.1 := by
    rw [a.2.property.2.2.2.2.1,b.2.property.2.2.2.2.1,hp,hl]
  have hEnd : a.2.val.2.2.2 = b.2.val.2.2.2 := by
    have ha := a.2.property.2.2.2.2.2
    have hb := b.2.property.2.2.2.2.2
    by_cases h : a.2.val.2.1 = ⊤
    · rw [if_pos h] at ha
      rw [if_pos (hl.symm.trans h)] at hb
      exact ha.trans hb.symm
    · rw [if_neg h] at ha
      rw [if_neg (hl ▸ h)] at hb
      have h' := ha.2.1
      have h'' := hb.2.1
      rw [hp,hl] at h'
      exact h'.trans h''.symm
  exact Prod.ext ht (Subtype.ext (Prod.ext hp (Prod.ext hl (Prod.ext hDepth hEnd))))
