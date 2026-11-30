-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ladderObservablesMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:09:33.904482+00:00
-- url     : https://prove2.me/submissions/38db314b-f4d6-4133-9565-42c7103de2ab

import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    Measurable totalLocalTime ∧ Measurable killed := by
  classical
  dsimp only
  letI : P.IsComplete := ⟨fun A hA => hLocal.1.2 0 A (hComplete 0 A hA)⟩
  have hLmeas : ∀ t, Measurable (L t) := fun t =>
    (hLocal.2.2.1 t).mono (hLocal.1.2 t) le_rfl
  let total : Omega → WithTop NNReal := fun w =>
    sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ)
  have hTot : Measurable total := by
    apply (aemeasurable_iff_measurable (μ := P)).mp
    have hm : Measurable (fun w => ⨆ n : Nat, (L (n : NNReal) w : WithTop NNReal)) :=
      Measurable.iSup fun n => WithTop.measurable_coe.comp (hLmeas n)
    apply hm.aemeasurable.congr
    filter_upwards [hLocal.2.2.2.1] with w hw
    apply le_antisymm
    · apply iSup_le
      intro n
      exact le_sSup ⟨(n : NNReal), Set.mem_univ _, rfl⟩
    · apply sSup_le
      rintro _ ⟨t, -, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact (WithTop.coe_le_coe.mpr (hw.2.1 hn.le)).trans (le_iSup (fun n : Nat => (L (n : NNReal) w : WithTop NNReal)) n)
  refine ⟨hTot, measurable_pi_lambda _ (fun s => ?_)⟩
  have hInv : Measurable (fun w => inverseLocalTime L s w) := by
    apply measurable_of_Iic
    intro u
    cases u using WithTop.recTopCoe with
    | top => simp
    | coe t =>
      exact hLocal.1.2 t _
        ((Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete P F X L hLocal hComplete s).1 t)
  let T : Omega → NNReal := fun w => (inverseLocalTime L s w).untopD 0
  have hT : Measurable T := (WithTop.measurable_untopD 0).comp hInv
  have hXT : Measurable (fun w => X (T w) w) := by
    apply (aemeasurable_iff_measurable (μ := P)).mp
    exact Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation P X hX.1
      (by filter_upwards [hX.2.2.2.2] with w hw; exact fun t => (hw t).1) T hT
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let S := insert 0 D
  have hSc : S.Countable := hDc.insert 0
  have hSd : Dense S := hDd.mono (Set.subset_insert _ _)
  have hS0 : (0 : NNReal) ∈ S := Set.mem_insert _ _
  letI : Countable S := hSc.to_subtype
  letI : Nonempty S := ⟨⟨0, hS0⟩⟩
  let g : S → Omega → Real := fun u w => if u.1 ≤ T w then X u.1 w else X 0 w
  have hg : ∀ u, Measurable (g u) := fun u =>
    Measurable.ite (measurableSet_le measurable_const hT) (hX.1 _) (hX.1 0)
  have hSup : Measurable (fun w => runningMaximum X (T w) w) := by
    apply (aemeasurable_iff_measurable (μ := P)).mp
    apply ((Measurable.iSup hg).max hXT).aemeasurable.congr
    filter_upwards [hX.2.2.2.2] with w hw
    have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun t => X t w) (fun t => (hw t).1) (fun t => by
        rcases (hw t).2 with h | h
        · subst t
          exact ⟨X 0 w, by simp⟩
        · exact h) (T w)
    have hB : BddAbove (Set.range fun u : S => g u w) := by
      obtain ⟨b, hb⟩ := hb
      refine ⟨b, ?_⟩
      rintro _ ⟨u, rfl⟩
      change (if u.1 ≤ T w then X u.1 w else X 0 w) ≤ b
      split
      · rename_i h
        exact hb ⟨⟨u.1, ⟨zero_le, h⟩⟩, rfl⟩
      · exact hb ⟨⟨0, ⟨le_rfl, zero_le⟩⟩, rfl⟩
    have hB' : BddAbove (Set.range fun u : {u : NNReal // u ∈ S ∧ u ≤ T w} =>
        X u.1 w) := by
      obtain ⟨b, hb⟩ := hb
      refine ⟨b, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact hb ⟨⟨u.1, ⟨zero_le, u.2.2⟩⟩, rfl⟩
    letI : Nonempty {u : NNReal // u ∈ S ∧ u ≤ T w} := ⟨⟨0, hS0, zero_le⟩⟩
    have hEq : (⨆ u : S, g u w) =
        ⨆ u : {u : NNReal // u ∈ S ∧ u ≤ T w}, X u.1 w := by
      apply le_antisymm
      · apply ciSup_le
        intro u
        change (if u.1 ≤ T w then X u.1 w else X 0 w) ≤ _
        split
        · rename_i h
          exact le_ciSup hB' ⟨u.1, u.2, h⟩
        · exact le_ciSup hB' ⟨0, hS0, zero_le⟩
      · apply ciSup_le
        intro u
        have h := le_ciSup hB (⟨u.1, u.2.1⟩ : S)
        simpa [g, u.2.2] using h
    rw [hEq]
    unfold runningMaximum
    rw [Set.image_eq_range]
    exact (AvramDividend.Classical.dense_timeSup_with_endpoint
      (fun t => X t w) (fun t => (hw t).1) S hSd hS0 (T w) hb).symm
  exact Measurable.ite (measurableSet_lt measurable_const hTot)
    ((WithTop.measurable_coe.comp hT).prodMk
      (WithTop.measurable_coe.comp ((show Measurable Real.toNNReal from by fun_prop).comp hSup)))
    measurable_const
