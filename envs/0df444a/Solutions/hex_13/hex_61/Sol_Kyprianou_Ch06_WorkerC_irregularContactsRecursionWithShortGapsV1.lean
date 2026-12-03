-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularContactsRecursionWithShortGapsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T19:30:07.377246+00:00
-- url     : https://prove2.me/submissions/dd6c09e5-5297-46c2-a3ea-77d89d2680ee

import Theorems.hex_00.hex_da.Thm_Kyprianou_Ch06_WorkerC_irregularContactsStoppingOnlyV1
import Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Theorems.hex_6f.hex_91.Thm_Kyprianou_Ch06_WorkerC2_positiveRawContactLowerEnvelope
import Theorems.hex_cd.hex_fd.Thm_Kyprianou_Ch06_WorkerC2_positiveDelayThreshold
import Theorems.hex_cb.hex_65.Thm_Kyprianou_Ch03_strongMarkovFiniteStoppedEventMeasV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

open ProbabilityTheory Set
open scoped Topology
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0)) :
    ∃ (T : Nat → Omega → WithTop NNReal) (d : NNReal) (p : ENNReal), 0 < d ∧ p < 1 ∧ (∀ w : Omega, T 0 w = 0) ∧ (∀ (n : Nat) (w : Omega), T (n + 1) w = sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | T n w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) ∧ (∀ w : Omega, Monotone (fun n => T n w)) ∧ (∀ n : Nat, IsStopTime F (T n)) ∧ (∀ (n : Nat) (B : Set Omega), @MeasurableSet Omega (InformationAtStop F (T n)) B → P {w | w ∈ B ∧ T (n + 1) w ≠ ⊤ ∧ T (n + 1) w ≤ T n w + (d : WithTop NNReal)} ≤ p * P {w | w ∈ B ∧ T n w ≠ ⊤}) := by
  classical
  letI : P.IsComplete := ⟨fun A hA => hF.1.2 0 A (hComplete 0 A hA)⟩
  let G : Filtration NNReal (inferInstance : MeasurableSpace Omega) := ⟨F,hF.1.1,hF.1.2⟩
  obtain ⟨T,h0,hrec,hmon,hstop⟩ := Kyprianou.Ch06.WorkerC.irregularContactsStoppingOnlyV1
    P F X hX hF hComplete hAdapted hIndependentOfPast hirreg
  obtain ⟨H,hHm,hHz,hH⟩ := Kyprianou.Ch06.WorkerC2.positiveRawContactLowerEnvelope P X hX hirreg
  let W : Omega → (NNReal → Real) := fun w t => X t w
  have hW : Measurable W := measurable_pi_lambda _ hX.1
  obtain ⟨d,hd,hp⟩ := Kyprianou.Ch06.WorkerC2.positiveDelayThreshold P
    (fun w => H (W w)) (hHm.comp hW) hHz
  let E : Set (NNReal → Real) := {z | H z ≤ (d : WithTop NNReal)}
  have hE : MeasurableSet E := measurableSet_le hHm measurable_const
  refine ⟨T,d,P (W ⁻¹' E),hd,hp,h0,hrec,hmon,hstop,?_⟩
  intro n B hB
  let R : Omega → NNReal := fun w => (T n w).untopD 0
  let Y : Omega → (NNReal → Real) := fun w u => X (R w + u) w - X (R w) w
  let D : Set Omega := {w | T n w ≠ ⊤}
  have hfin (w : Omega) (hw : T n w ≠ ⊤) : T n w = (R w : WithTop NNReal) := by
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hw
    rw [← hr]
    simp only [R,← hr,WithTop.untopD_coe]
  have hB' : ∀ s : NNReal, MeasurableSet[G s]
      (B ∩ {w | T n w ≤ (s : WithTop NNReal)}) :=
    (Kyprianou.Ch06.WorkerC.stoppedInformationCharacterisation F (T n) (hstop n) B).mp hB
  have hBD : MeasurableSet (B ∩ D) :=
    Kyprianou.Ch03.strongMarkovFiniteStoppedEventMeasV1 G (T n) (hstop n) B hB'
  obtain ⟨hY,hLaw⟩ := Kyprianou.Ch06.WorkerC.generalStoppedLevyPathLaw
    P G X hX hIndependentOfPast (T n) (hstop n) R hfin
  have hrestr := hY.mono_measure
    (Measure.restrict_mono (s := B ∩ D) inter_subset_right le_rfl)
  have hEq := congrArg (fun M : Measure (NNReal → Real) => M E) (hLaw B hB')
  rw [Measure.map_apply_of_aemeasurable hrestr hE, Measure.restrict_apply' hBD,
      Measure.smul_apply, Measure.map_apply hW hE, smul_eq_mul] at hEq
  change _ ≤ P (W ⁻¹' E) * P (B ∩ D)
  rw [mul_comm, ← hEq]
  apply measure_mono_ae
  filter_upwards [hX.2.2.2.2] with w hw he
  have hD : T n w ≠ ⊤ := by
    intro ht
    have hh : T n w ≤ T (n+1) w := hmon w (Nat.le_succ n)
    rw [ht] at hh
    exact he.2.1 (top_unique hh)
  have ha := hfin w hD
  have hbb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hw u).1) (fun u => by
        rcases (hw u).2 with hu | hu
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact hu) t
    exact ⟨b,fun y ⟨u,hu,heq⟩ => heq ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
  have hYr (t : NNReal) : ContinuousWithinAt (Y w) (Ici t) t := by
    apply ContinuousWithinAt.sub _ continuousWithinAt_const
    exact ((hw (R w+t)).1).comp (continuousWithinAt_const.add continuousWithinAt_id)
      (fun v hv => add_le_add_right hv (R w))
  have hYb (t : NNReal) : BddAbove (Y w '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := hbb (R w+t)
    exact ⟨b-X (R w) w,fun y ⟨u,hu,heq⟩ => heq ▸
      sub_le_sub_right (hb ⟨R w+u,⟨zero_le,add_le_add_right hu.2 _⟩,rfl⟩) _⟩
  have hCandidate (r : NNReal) (hr : T n w < (r : WithTop NNReal))
      (hc : r ∈ MaximumContactTimes X w) :
      H (Y w) ≤ ((r-R w : NNReal) : WithTop NNReal) := by
    have hlt := WithTop.coe_lt_coe.mp (ha.symm.trans_lt hr)
    have hsum : R w + (r-R w) = r := add_tsub_cancel_of_le hlt.le
    have hAt : Y w (r-R w) = sSup (Y w '' Icc 0 (r-R w)) := by
      apply le_antisymm
      · exact le_csSup (hYb _) ⟨_,⟨zero_le,le_rfl⟩,rfl⟩
      · apply csSup_le (show (Y w '' Icc 0 (r-R w)).Nonempty from
            ⟨Y w 0,0,⟨le_rfl,zero_le⟩,rfl⟩)
        intro y hy
        obtain ⟨v,hv,rfl⟩ := hy
        change X (R w+v) w-X (R w) w ≤ X (R w+(r-R w)) w-X (R w) w
        rw [hsum]
        apply sub_le_sub_right
        change X r w = runningMaximum X r w at hc
        rw [hc]
        exact le_csSup (hbb r) ⟨R w+v,⟨zero_le,hsum ▸ add_le_add_right hv.2 (R w)⟩,rfl⟩
    exact hH (Y w) hYr hYb _ (tsub_pos_of_lt hlt) hAt
  refine ⟨?_,he.1,hD⟩
  change H (Y w) ≤ (d : WithTop NNReal)
  have hLower : (R w : WithTop NNReal) + H (Y w) ≤ T (n+1) w := by
    rw [hrec]
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    have hlt := WithTop.coe_lt_coe.mp (ha.symm.trans_lt hr.1)
    calc
      _ ≤ (R w : WithTop NNReal) + ((r-R w : NNReal) : WithTop NNReal) :=
        add_le_add_right (hCandidate r hr.1 hr.2) _
      _ = _ := by rw [← WithTop.coe_add, add_tsub_cancel_of_le hlt.le]
  have hLe := hLower.trans he.2.2
  rw [ha] at hLe
  cases hh : H (Y w) with
  | top =>
    have ht : (⊤ : WithTop NNReal) ≤ ((R w+d : NNReal) : WithTop NNReal) := by
      simpa only [hh, WithTop.add_top, WithTop.coe_add] using hLe
    exact False.elim (WithTop.coe_ne_top (top_unique ht))
  | coe b =>
    have hb : ((R w+b : NNReal) : WithTop NNReal) ≤ ((R w+d : NNReal) : WithTop NNReal) := by
      simpa [hh, WithTop.coe_add] using hLe
    exact WithTop.coe_le_coe.mpr (le_of_add_le_add_left (WithTop.coe_le_coe.mp hb))
