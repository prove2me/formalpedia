-- Prove2me | solution 1 for Kyprianou.Ch06.entranceZeroAndPositivePersistence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:35:05.482244+00:00
-- url     : https://prove2.me/submissions/ca412923-04b3-436f-92ce-4d8863ff23d5

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.Order.Field
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A zero positive-time entrance infimum is equivalent to entrances at
arbitrarily small strictly positive times. A failure of full regularity
gives positive outer probability of persistence outside the target set. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (B : Set Real) :
    (∀ w, firstEntranceTime X 0 B w=0 ↔
       ∀ d : NNReal, 0<d → ∃ t : NNReal, 0<t ∧ t<d ∧ X t w∈B) ∧
    (¬ IsRegularFor P X 0 B →
       ∃ d : NNReal, 0<d ∧ 0<P {w | ∀ t : NNReal, 0<t → t<d → X t w∉B}) := by
  have he (w : Omega) : firstEntranceTime X 0 B w=0 ↔
      ∀ d : NNReal, 0<d → ∃ t : NNReal, 0<t ∧ t<d ∧ X t w∈B := by
    unfold firstEntranceTime
    simp only [zero_add]
    let A := ((fun t : NNReal => (t:WithTop NNReal)) '' {t : NNReal | 0<t ∧ X t w∈B})
    change sInf A=0 ↔ _
    constructor
    · intro h d hd
      by_contra! hn
      have hl : (d:WithTop NNReal)≤ sInf A := le_sInf fun z hz => by
        obtain ⟨t,ht,rfl⟩ := hz
        exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hlt => hn t ht.1 hlt ht.2))
      rw [h] at hl
      exact (not_le_of_gt (WithTop.coe_lt_coe.mpr hd)) hl
    · intro h
      apply le_antisymm _ (zero_le)
      by_contra! hn
      by_cases ht : sInf A=⊤
      · obtain ⟨t,ht0,ht1,htB⟩ := h 1 zero_lt_one
        have hle : sInf A≤(t:WithTop NNReal) := sInf_le ⟨t,⟨ht0,htB⟩,rfl⟩
        rw [ht] at hle
        exact (not_le_of_gt (WithTop.coe_lt_top _)) hle
      · obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp ht
        have hd0 : 0<d := WithTop.coe_lt_coe.mp (by simpa [← hd] using hn)
        obtain ⟨t,ht0,ht1,htB⟩ := h d hd0
        have hle : sInf A≤(t:WithTop NNReal) := sInf_le ⟨t,⟨ht0,htB⟩,rfl⟩
        rw [← hd] at hle
        exact (not_le_of_gt (WithTop.coe_lt_coe.mpr ht1)) hle
  refine ⟨he,?_⟩
  intro hnr
  let R : Set Omega := {w | firstEntranceTime X 0 B w=0}
  have hR : P R≠1 := hnr
  have hRc : P Rᶜ≠0 := by
    intro h
    have hle := measure_union_le R Rᶜ (μ := P)
    rw [Set.union_compl_self,measure_univ,h,add_zero] at hle
    exact hR (le_antisymm prob_le_one hle)
  let E (n : Nat) := {w | ∀ t : NNReal, 0<t → t<1/((n:NNReal)+1) → X t w∉B}
  have hE : (⋃ n : Nat, E n)=Rᶜ := by
    ext w
    simp only [Set.mem_iUnion,Set.mem_compl_iff,R,Set.mem_setOf_eq,he]
    constructor
    · rintro ⟨n,hn⟩ h
      obtain ⟨t,ht0,ht1,htB⟩ := h (1/((n:NNReal)+1)) (by positivity)
      exact hn t ht0 ht1 htB
    · intro h
      push_neg at h
      obtain ⟨d,hd,hp⟩ := h
      obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
      have hn' : 1/((n:NNReal)+1)<d := by
        apply (div_lt_iff₀ (by positivity)).mpr
        have h := (div_lt_iff₀ hd).mp hn
        nlinarith
      exact ⟨n,fun t ht0 ht1 => hp t ht0 (ht1.trans hn')⟩
  have hpos : P (⋃ n : Nat, E n) ≠ 0 := by rwa [hE]
  obtain ⟨n,hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hpos
  exact ⟨1/((n:NNReal)+1),by positivity,hn⟩
