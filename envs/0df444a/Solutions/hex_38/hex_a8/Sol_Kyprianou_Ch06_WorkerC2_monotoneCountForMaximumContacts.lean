-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.monotoneCountForMaximumContacts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T03:47:51.112833+00:00
-- url     : https://prove2.me/submissions/eea995b9-b85a-45cf-9cc8-520eff02f618

-- Child Nmono for f9e E150 split: dense mesh + delayed stops + monotone count.
-- Imports mission-linked Proved 0913/0838/401e genuinely; parent f9e will import this child toward f7d.
-- Split discipline: single file, >5 lines, <250 lines.
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_09.hex_13.Thm_Kyprianou_Ch06_WorkerC1_delayedContactInGivenFiltration
import Theorems.hex_08.hex_38.Thm_Kyprianou_Ch06_WorkerC2_contactCountFromDelayedStops
import Theorems.hex_40.hex_1e.Thm_Kyprianou_Ch06_WorkerC2_monotoneContactCountVersion
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hFin' : ∀ᵐ w ∂P, ∀ t : NNReal,
      ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).Finite) :
    ∃ (Nmono : NNReal → Omega → Nat),
      (∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t)) ∧
      (∀ w, Monotone (fun t => Nmono t w)) ∧
      (∀ᵐ w ∂P, ∀ t : NNReal,
        Nmono t w = ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard) ∧
      (∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w) := by
  have hd_ex : ∃ d : Nat → NNReal, Dense (Set.range d) ∧ ∀ j, 0 < d j := by
    have hne : Nonempty {q : Rat // 0 < (q : Real)} := ⟨⟨1, by norm_num⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat (α := {q : Rat // 0 < (q : Real)})
    let d : Nat → NNReal := fun n => ⟨((e n).1 : Real), le_of_lt (e n).2⟩
    have hpos : ∀ j, 0 < d j := fun j => NNReal.coe_pos.mpr (e j).2
    refine ⟨d, ?_, hpos⟩
    rw [Metric.dense_iff]
    intro x eps heps
    have hlo : max (0 : Real) ((x : Real) - eps / 2) < (x : Real) + eps / 2 :=
      max_lt (by linarith) (by linarith)
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlo
    have hq_pos : (0 : Real) < (q : Real) := lt_of_le_of_lt (le_max_left 0 _) hqlo
    obtain ⟨n, hn⟩ := he ⟨q, hq_pos⟩
    have hdn : ((d n : Real) = ((q : Real))) := by
      simp only [d]
      exact congrArg (fun r : Rat => (r : Real)) (congrArg Subtype.val hn)
    have hdist : dist (d n) x < eps := by
      rw [NNReal.dist_eq, hdn]
      have hmem1 : (x : Real) - eps / 2 < (q : Real) :=
        lt_of_le_of_lt (le_max_right _ _) hqlo
      have habs : |(x : Real) - (q : Real)| < eps := by
        rw [abs_lt]
        constructor
        · linarith
        · linarith [hmem1, hqhi, heps]
      rw [abs_sub_comm] at habs; exact habs
    exact ⟨d n, Metric.mem_ball.mpr hdist, ⟨n, rfl⟩⟩
  obtain ⟨d, hd_dense, hd_pos⟩ := hd_ex
  have hStopFam : ∀ j, IsStopTime F (fun w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ MaximumContactTimes X w})) := by
    intro j
    have h1 := Kyprianou.Ch06.WorkerC1.delayedContactInGivenFiltration
      P F X hX hF hComplete hAdapted (a := d j)
    exact h1.1
  have hAttFam : ∀ᵐ w ∂P, ∀ j,
      (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ MaximumContactTimes X w}) ≠ ⊤ →
        (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ MaximumContactTimes X w})).untopD 0 ∈
          MaximumContactTimes X w ∧
        d j ≤ (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ MaximumContactTimes X w})).untopD 0) := by
    rw [MeasureTheory.ae_all_iff]
    intro j
    have h2 := (Kyprianou.Ch06.WorkerC1.delayedContactInGivenFiltration
      P F X hX hF hComplete hAdapted (a := d j)).2
    filter_upwards [h2] with w hw hne
    exact ⟨(hw hne).2, (hw hne).1⟩
  have hCountMeas : ∀ t, @Measurable Omega Nat (F t) inferInstance
      (fun w => ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard) :=
    Kyprianou.Ch06.WorkerC2.contactCountFromDelayedStops P F hF hComplete
      (MaximumContactTimes X) d hd_dense hd_pos hFin' hStopFam hAttFam
  obtain ⟨Nmono, hNmeas, hNmono, hNae, hNloc⟩ :=
    Kyprianou.Ch06.WorkerC2.monotoneContactCountVersion P F hComplete
      (MaximumContactTimes X) hFin' hCountMeas
  exact ⟨Nmono, hNmeas, hNmono, hNae, hNloc⟩
