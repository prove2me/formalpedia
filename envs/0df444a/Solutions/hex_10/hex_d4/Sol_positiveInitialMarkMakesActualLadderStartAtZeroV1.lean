-- Prove2me | solution 1 for positiveInitialMarkMakesActualLadderStartAtZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:08:26.717174+00:00
-- url     : https://prove2.me/submissions/8cf1cf5c-2b9c-4d13-869c-b050cedea544

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Complex.Exponential
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hm : IsIndependentlyMarkedMaximumClock P X L) :
    ∀ᵐ w ∂P, inverseLocalTime L 0 w = (0:WithTop NNReal) ∧ ((inverseLocalTime L 0 w).untopD 0,
      (runningMaximum X ((inverseLocalTime L 0 w).untopD 0) w).toNNReal) = (0,0) := by
  classical
  let Y : NNReal → Omega → NNReal × NNReal := fun r w =>
    ((inverseLocalTime L r w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
  change ∀ᵐ w ∂P, inverseLocalTime L 0 w = (0:WithTop NNReal) ∧ Y 0 w = (0,0)
  obtain ⟨lam,hlam,M,hMm,hMtail,_,_,hMshape⟩ := hm
  have hPOS : ∀ᵐ w ∂P, 0 < M 0 w := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hMm 0))).2
    simpa using hMtail 0 0
  filter_upwards [hPOS,hMshape,hX.2.1] with w hp hw hx
  obtain ⟨S0,hS0⟩ := hw 0
  have he : S0.toFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hh := S0.mem_toFinset.mp ht
    exact (not_lt_of_ge hh.2.1) hh.1
  rw [he] at hS0
  simp only [Finset.card_empty,zero_add,Finset.sum_range_one] at hS0
  have hpL : 0 < L 0 w := by rw [hS0]; exact hp
  have hi : inverseLocalTime L 0 w = (0:WithTop NNReal) := by
    apply le_antisymm _ bot_le
    unfold inverseLocalTime
    apply sInf_le
    exact ⟨0,hpL,rfl⟩
  have hmax : runningMaximum X 0 w = 0 := by
    simp [runningMaximum,hx]
  exact ⟨hi,by simp [Y,hi,hmax]⟩
