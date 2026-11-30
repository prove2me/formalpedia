-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.negativeDriftMarkedClockWitness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:32:39.518706+00:00
-- url     : https://prove2.me/submissions/95e42fcf-cb07-4788-a339-2a22be1a87bc

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_dc.hex_c5.Thm_Kyprianou_Ch06_WorkerC_markedClockStieltjesSupport
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Negative unit drift with only its initial exponential contact mark
satisfies every admissible-clock and usual-filtration hypothesis. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (M : Nat → Omega → NNReal)
    (hm : ∀ i, Measurable (M i))
    (htail : ∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
      ENNReal.ofReal (Real.exp (-(t : Real))))
    (hi : ∀ (k : Nat) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, M i w ∈ A i} = ∏ i : Fin k, P {w | M i w ∈ A i}) :
    let X : NNReal → Omega → Real := fun t _ => -(t : Real)
    let L : NNReal → Omega → NNReal := fun _ w => M 0 w
    let F : NNReal → MeasurableSpace Omega := fun _ => inferInstance
    IsRealLevyProcess P X ∧ IsAdmissibleLocalTimeAtMaximum P F X L ∧
    (∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A) ∧
    (∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t)) ∧
    (∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ (∀ i : Fin k, X (s + times i) w - X s w ∈ A i)} =
      P B * P {w | ∀ i : Fin k, X (times i) w ∈ A i}) ∧
    P {w | BddAbove (range (fun t : NNReal => X t w))} = 1 ∧
    P {w | ∀ t : NNReal, X t w = 0} = 0 := by
  classical
  dsimp only
  let X : NNReal → Omega → Real := fun t _ => -(t : Real)
  let L : NNReal → Omega → NNReal := fun _ w => M 0 w
  let F : NNReal → MeasurableSpace Omega := fun _ => inferInstance
  change IsRealLevyProcess P X ∧ IsAdmissibleLocalTimeAtMaximum P F X L ∧ _
  have hmax (t : NNReal) (w : Omega) : runningMaximum X t w = 0 := by
    unfold runningMaximum
    apply le_antisymm
    · apply csSup_le
      · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      · rintro y ⟨u,hu,rfl⟩
        exact neg_nonpos.mpr u.coe_nonneg
    · have hb : BddAbove ((fun u : NNReal => X u w) '' Icc 0 t) := by
        refine ⟨0,?_⟩
        rintro y ⟨u,hu,rfl⟩
        exact neg_nonpos.mpr u.coe_nonneg
      exact le_csSup hb ⟨0,⟨le_rfl,zero_le⟩,by simp [X]⟩
  have hcontact (w : Omega) : MaximumContactTimes X w = {0} := by
    ext t
    simp [MaximumContactTimes,hmax,X]
  have hirr : IsIrregularFor P X 0 (Ici 0) := by
    unfold IsIrregularFor firstEntranceTime
    have he (w : Omega) : {t : NNReal | 0 < t ∧ 0 ≤ X t w} = ∅ := by
      ext t
      simp only [X,mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro h
      have hp : (0 : Real) < (t : Real) := by exact_mod_cast h.1
      linarith [h.2]
    have hh : {w : Omega | sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | 0 < t ∧ (0 : Real) + X t w ∈ Ici 0}) = 0} = ∅ := by
      ext w
      simp only [zero_add,mem_Ici,he,Set.image_empty,sInf_empty,mem_empty_iff_false]
      simp
    rw [hh,measure_empty]
  have hpositive : ∀ᵐ w ∂P, ∀ i : Nat, 0 < M i w := by
    apply ae_all_iff.mpr
    intro i
    have hp : P {w | 0 < M i w} = 1 := by simpa using htail i 0
    exact (mem_ae_iff_prob_eq_one ((hm i) measurableSet_Ioi)).mpr hp
  have hmarked : IsIndependentlyMarkedMaximumClock P X L := by
    refine ⟨1,zero_lt_one,M,hm,?_,hi,?_,?_⟩
    · intro i t; simpa using htail i t
    · intro k m A B times hA hB
      by_cases h : ∀ j : Fin m, -(times j : Real) ∈ B j
      · simp [X,h]
      · simp [X,h]
    · apply ae_of_all
      intro w t
      have he : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} = ∅ := by
        ext u
        simp only [hmax,X,mem_setOf_eq,neg_eq_zero,NNReal.coe_eq_zero,mem_empty_iff_false,iff_false]
        rintro ⟨hp,_,rfl⟩
        exact lt_irrefl 0 hp
      refine ⟨he ▸ finite_empty,?_⟩
      simp [L,he]
  have hlevy : IsRealLevyProcess P X := by
    refine ⟨fun _ => measurable_const,ae_of_all _ (by intro w; simp [X]),?_,?_,?_⟩
    · intro s t
      congr 1
      funext w
      simp [X]
    · intro n times ht A hA
      by_cases h : ∀ i : Fin n, -(times i.succ : Real) - -(times i.castSucc : Real) ∈ A i
      · have he (i : Fin n) : {w : Omega | X (times i.succ) w - X (times i.castSucc) w ∈ A i} = univ := by ext w; exact iff_true_intro (h i)
        have hall : {w : Omega | ∀ i : Fin n, X (times i.succ) w - X (times i.castSucc) w ∈ A i} = univ := by
          ext w; exact iff_true_intro h
        simp [hall,he]
      · push_neg at h
        obtain ⟨i,hi'⟩ := h
        have he : {w : Omega | ∀ j : Fin n, X (times j.succ) w - X (times j.castSucc) w ∈ A j} = ∅ := by
          ext w; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]; intro hw; exact hi' (hw i)
        rw [he,measure_empty]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        have he' : {w : Omega | X (times i.succ) w - X (times i.castSucc) w ∈ A i} = ∅ := by ext w; exact iff_false_intro hi'
        rw [he',measure_empty]
    · apply ae_of_all
      intro w t
      have hc : Continuous (fun u : NNReal => X u w) := NNReal.continuous_coe.neg
      exact ⟨hc.continuousWithinAt,Or.inr ⟨X t w,hc.continuousAt.continuousWithinAt⟩⟩
  have hreg : LocalTimeRegeneration P F X L := by
    intro T hT hb A hA B hB
    let z : NNReal → Real × Real × NNReal := fun u => (-(u : Real),(u : Real),0)
    have ho (w : Omega) : OriginalLocalTimeTriple X L w = z := by
      funext u
      simp [OriginalLocalTimeTriple,drawdown,hmax,X,L,z]
    have hs (w : Omega) (hT' : T w ≠ ⊤) (hc : X ((T w).untopD 0) w = runningMaximum X ((T w).untopD 0) w) :
        ShiftedLocalTimeTriple X L T w = z := by
      have hzero : (T w).untopD 0 = 0 := by simpa [X,hmax] using hc
      funext u
      simp [ShiftedLocalTimeTriple,hT',hzero,drawdown,hmax,X,L,z]
    have hae : ∀ᵐ w ∂P, T w ≠ ⊤ → X ((T w).untopD 0) w = runningMaximum X ((T w).untopD 0) w := by
      rw [ae_iff]
      simpa only [_root_.not_imp] using hb
    have he : {w | T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B}
        =ᵐ[P] {w | T w ≠ ⊤ ∧ w ∈ A ∧ z ∈ B} := by
      filter_upwards [hae] with w hw
      apply propext
      change (T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B) ↔ (T w ≠ ⊤ ∧ w ∈ A ∧ z ∈ B)
      by_cases ht : T w = ⊤
      · simp [ht]
      · simp [hs w ht (hw ht)]
    rw [measure_congr he]
    by_cases hz : z ∈ B <;> simp [ho,hz]
  have hsupp : ∀ᵐ w ∂P, HasLocalTimeSupportAtMaximum X L w := by
    filter_upwards [hpositive] with w hw
    have hfin (t : NNReal) : ((∅ : Set NNReal) ∩ Ioc 0 t).Finite := by simp
    obtain ⟨f,hf,hf'⟩ := Kyprianou.Ch06.WorkerC.markedClockStieltjesSupport
      ∅ hfin (fun i => M i w) hw (fun t => L t w)
      (by intro t; simp [L]) (by intro a b hab; rfl)
      (by intro t; exact continuousWithinAt_const)
    refine ⟨f,hf,?_⟩
    simpa [hcontact] using hf'
  have hnonzero : P {w | L 0 w ≠ 0} = 1 := by
    have he : {w | L 0 w ≠ 0} = {w | 0 < M 0 w} := by ext w; simp [L,pos_iff_ne_zero]
    rw [he,htail]; simp
  have hlocal : IsAdmissibleLocalTimeAtMaximum P F X L := by
    refine ⟨⟨monotone_const,fun _ => le_rfl⟩,?_,fun _ => hm 0,?_,⟨0,by rw [hnonzero]; exact zero_lt_one⟩,hreg,?_,fun _ => hmarked⟩
    · intro t
      unfold F
      rw [iInf_const]

    · filter_upwards [hsupp] with w hw
      exact ⟨fun _ => continuousWithinAt_const,monotone_const,hw⟩
    · intro h
      unfold IsRegularFor at h
      unfold IsIrregularFor at hirr
      rw [hirr] at h
      exact (zero_ne_one h).elim
  refine ⟨hlevy,hlocal,fun t A hA => measurableSet_of_null hA,
    fun _ => measurable_const,?_,?_,?_⟩
  · intro s k times A B hA hB
    have he (w : Omega) (i : Fin k) : X (s+times i) w-X s w = X (times i) w := by simp [X]
    by_cases h : ∀ i : Fin k, -(times i : Real) ∈ A i
    · have ha : {w | w ∈ B ∧ (∀ i : Fin k, X (s + times i) w - X s w ∈ A i)} = B := by
        ext w; simp only [mem_setOf_eq,he]; exact and_iff_left h
      have hb : {w | ∀ i : Fin k, X (times i) w ∈ A i} = univ := by ext w; exact iff_true_intro h
      rw [ha,hb,measure_univ,mul_one]
    · have ha : {w | w ∈ B ∧ (∀ i : Fin k, X (s + times i) w - X s w ∈ A i)} = ∅ := by
        ext w; simp only [mem_setOf_eq,he,mem_empty_iff_false,iff_false]; exact fun hw => h hw.2
      have hb : {w | ∀ i : Fin k, X (times i) w ∈ A i} = ∅ := by ext w; exact iff_false_intro h
      rw [ha,hb,measure_empty,mul_zero]
  · have he : {w | BddAbove (range (fun t : NNReal => X t w))} = univ := by
      ext w; simp only [mem_setOf_eq,mem_univ,iff_true]
      refine ⟨0,?_⟩
      rintro y ⟨u,rfl⟩
      exact neg_nonpos.mpr u.coe_nonneg
    rw [he,measure_univ]
  · have he : {w | ∀ t : NNReal, X t w = 0} = ∅ := by
      ext w; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro h
      simpa [X] using h 1
    rw [he,measure_empty]
