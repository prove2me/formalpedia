-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.boundedSupremumZeroOrFiniteClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:58:47.506989+00:00
-- url     : https://prove2.me/submissions/f8a71cae-04d8-4428-b14a-e32de3c4ac05

import Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_positiveTailBoundedContacts
import Theorems.hex_54.hex_7b.Thm_Kyprianou_Ch06_WorkerC_nonpositiveLevyAntitone
import Theorems.hex_f9.hex_75.Thm_Kyprianou_Ch06_WorkerC_antitoneLevyZeroOrBoundedContacts
import Theorems.hex_87.hex_c4.Thm_Kyprianou_Ch06_WorkerC_boundedContactsFiniteLifetime
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Under bounded supremum, a nonzero Lévy process has finite clock lifetime. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hb : P {w | BddAbove (range (fun t => X t w))} = 1) :
    (∀ᵐ w ∂P, ∀ t, X t w = 0) ∨
      (∀ᵐ w ∂P, sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ) ≠ ⊤) := by
  classical
  let E : Set Omega := ⋃ n : Nat, ⋂ q : ℚ≥0, {w | X (q : NNReal) w ≤ (n : Real)}
  have hE : MeasurableSet E :=
    MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
      measurableSet_le (hX.1 _) measurable_const
  have he : {w | BddAbove (range (fun t => X t w))} =ᵐ[P] E := by
    filter_upwards [hX.2.2.2.2] with w hw
    apply propext
    change BddAbove (range (fun t => X t w)) ↔ w ∈ E
    have hEw : w ∈ E ↔ ∃ n : Nat, ∀ q : ℚ≥0, X (q : NNReal) w ≤ (n : Real) := by
      simp only [E,Set.mem_iUnion,Set.mem_iInter,Set.mem_ofPred_eq]
    rw [hEw]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨n,hn⟩ := exists_nat_gt b
      exact ⟨n,fun q => (hb ⟨q,rfl⟩).trans hn.le⟩
    · rintro ⟨n,hn⟩
      refine ⟨(n : Real),?_⟩
      rintro y ⟨t,rfl⟩
      by_contra! h
      obtain ⟨q,_,_,hq⟩ :=
        AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
          (fun v => X v w-(n : Real)) t (t+1) (by simp) (sub_pos.mpr h)
          ((hw t).1.sub continuousWithinAt_const)
      exact (not_lt_of_ge (hn q)) (sub_pos.mp hq)
  have hAE : ∀ᵐ w ∂P, BddAbove (range (fun t => X t w)) := by
    apply (ae_iff_measure_eq (hE.nullMeasurableSet.congr he.symm)).mpr
    simpa using hb
  have hCases : (∀ᵐ w ∂P, ∀ t, X t w = 0) ∨
      (∀ᵐ w ∂P, ∃ b : NNReal, MaximumContactTimes X w ⊆ Iic b) := by
    by_cases hpos : ∃ u : NNReal, ∃ δ : Real, 0 < δ ∧ 0 < P {w | δ < X u w}
    · exact Or.inr (Kyprianou.Ch06.WorkerC.positiveTailBoundedContacts
        P F X hX ⟨hLocal.1,hLocal.2.1⟩ hComplete hAdapted hIndependent hpos hAE)
    · have hn (t : NNReal) : P {w | 0 < X t w} = 0 := by
        have hsmall (n : Nat) : P {w | 1 / ((n : Real)+1) < X t w} = 0 :=
          le_antisymm (le_of_not_gt (fun h => hpos ⟨t,_,by positivity,h⟩)) bot_le
        have heq : {w | 0 < X t w} = ⋃ n : Nat, {w | 1 / ((n : Real)+1) < X t w} := by
          ext w
          simp only [mem_ofPred_eq,mem_iUnion]
          constructor
          · intro h
            obtain ⟨n,hn⟩ := exists_nat_gt (1 / X t w)
            refine ⟨n, (div_lt_iff₀ (by positivity)).mpr ?_⟩
            have h' := (div_lt_iff₀ h).mp hn
            nlinarith
          · rintro ⟨n,hn⟩
            exact (show (0 : Real) < 1 / ((n : Real)+1) by positivity).trans hn
        rw [heq]
        exact measure_iUnion_null hsmall
      have ha := Kyprianou.Ch06.WorkerC.nonpositiveLevyAntitone P F X hX hIndependent hn
      exact Kyprianou.Ch06.WorkerC.antitoneLevyZeroOrBoundedContacts
        P F X hX hAdapted hIndependent ha
  rcases hCases with h | h
  · exact Or.inl h
  · right
    filter_upwards [h,hLocal.2.2.2.1] with w hw hl
    obtain ⟨b,hb⟩ := hw
    rw [(Kyprianou.Ch06.WorkerC.boundedContactsFiniteLifetime X L w b hl.2.1 hl.2.2 hb).2]
    exact WithTop.coe_ne_top
