-- Prove2me | solution 1 for Kyprianou.Ch06.spitzerClosedRegularityCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:53:31.930549+00:00
-- url     : https://prove2.me/submissions/611e1df9-8334-4716-8d4d-60177ff4863a

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_6a.hex_55.Thm_Kyprianou_Ch06_spitzerMeshCore
import Theorems.hex_26.hex_48.Thm_Kyprianou_Ch06_spitzerOpenRegularityCriterion
import Theorems.hex_63.hex_f6.Thm_Kyprianou_Ch06_onlyCompoundPoissonHasClosedNotOpenRegularity
import Theorems.hex_c6.hex_c4.Thm_Kyprianou_Ch06_compoundPoissonZeroMarginalLowerBound
import Theorems.hex_db.hex_6d.Thm_Kyprianou_Ch06_compoundPoissonClosedDivergence
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hNotSubordinator : ¬ IsSubordinatorProcess P X) :
    (IsRegularFor P X 0 (Set.Ici 0) ↔
      NonnegativeOccupationDiverges P X) := by
  have hCore := spitzerMeshCore P X hX (Ici 0) (Or.inr rfl)
  constructor
  · intro hReg
    by_cases hOpen : IsRegularFor P X 0 (Ioi 0)
    · have hDiv := (spitzerOpenRegularityCriterion P X hX hNotSubordinator).mp hOpen
      unfold PositiveOccupationDiverges at hDiv
      unfold NonnegativeOccupationDiverges
      apply top_unique
      rw [← hDiv]
      apply lintegral_mono
      intro t
      apply mul_le_mul_right
      apply measure_mono
      intro w hw
      exact le_of_lt (show 0<X t.toNNReal w from hw)
    · have hCP := onlyCompoundPoissonHasClosedNotOpenRegularity P X hX hReg hOpen
      obtain ⟨r,hr⟩ := compoundPoissonZeroMarginalLowerBound P X hCP
      exact compoundPoissonClosedDivergence P X r hr
  · intro hDiv
    by_contra hn
    exact (hCore.2 hn).ne hDiv
