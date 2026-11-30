-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.delayedContactInGivenFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:08:46.347136+00:00
-- url     : https://prove2.me/submissions/254a9ac9-f1f9-45cd-9e99-ab283e455661

import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_3d.hex_15.Thm_Kyprianou_Ch06_WorkerC_delayedContactRawPathFunctional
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


open Set ProbabilityTheory
open scoped Topology

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
    (hComplete : ∀ t (A : Set Omega), P A = 0 → MeasurableSet[F t] A)
    (hAdapted : ∀ t, Measurable[F t] (X t))
    (a : NNReal) :
    let D : Omega → WithTop NNReal := fun w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})
    IsStopTime F D ∧
      (∀ᵐ w ∂P, D w ≠ ⊤ → a ≤ (D w).untopD 0 ∧
        (D w).untopD 0 ∈ MaximumContactTimes X w) := by
  classical
  letI : P.IsComplete := ⟨fun A hA => hF.2 0 A (hComplete 0 A hA)⟩
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY : IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  obtain ⟨G,hG,hGR,hGF⟩ := Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hRC : IsRightContinuousFiltration (fun t => G t) := by
    intro t
    apply le_antisymm
    · exact le_iInf fun u => G.mono u.2.le
    · have h := hGR.RC t
      rw [Filtration.rightCont_eq] at h
      apply le_trans _ h
      apply le_iInf
      intro j
      apply le_iInf
      intro hj
      exact iInf_le (fun u : {u : NNReal // t < u} => G u.1) ⟨j,hj⟩
  have hGC (t : NNReal) (A : Set Omega) (hA : P A = 0) :
      MeasurableSet[G t] A := by
    obtain ⟨N,hAN,hN,hNP⟩ := exists_measurable_superset_of_null hA
    rw [hG t]
    apply (show MeasurableSpace.generateFrom {S : Set Omega | ∃ N : Set Omega,
      @MeasurableSet Omega m N ∧ P N = 0 ∧ S ⊆ N} ≤ _ from le_sup_right)
    exact MeasurableSpace.measurableSet_generateFrom ⟨N,hN,hNP,hAN⟩
  have hEq : ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t = 0 <;> simp [Y,ht,hw]
  have hGA : ∀ t, Measurable[G t] (X t) :=
    (Kyprianou.Ch03.snlCommonVersionFiltrationFieldsV1 P G Y hY hG X hEq hX.1).1
  have hle (t : NNReal) : G t ≤ F t := by
    rw [hG t]
    apply sup_le
    · unfold PerfCorrMSQ.natFiltr
      apply iSup_le
      intro s
      apply iSup_le
      intro hst
      apply measurable_iff_comap_le.mp
      have hm : Measurable[F s] (Y s) := by
        by_cases hs : s = 0
        · simp [Y,hs]
        · simpa [Y,hs] using hAdapted s
      exact hm.mono (hF.1 hst) le_rfl
    · apply MeasurableSpace.generateFrom_le
      rintro A ⟨N,hN,hNP,hAN⟩
      exact hComplete t A (measure_mono_null hAN hNP)
  obtain ⟨hs,ha⟩ := WorkerC.delayedContactStopNatural P G X hX hG
    ⟨hGF,hRC⟩ hGC hGA a
  dsimp only at hs ha ⊢
  exact ⟨fun t => hle t _ (hs t), ha⟩
