-- Prove2me | solution 1 for Noba2021.Bridges.adaptedStrictPassageStopping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:04:37.835336+00:00
-- url     : https://prove2.me/submissions/8ade8d67-df07-431e-af92-37107a5c4561

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (Y : ℝ≥0 → Ω → ℝ) (a : ℝ) (hYa : Adapted F Y)
    (hYr : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t) :
    IsStoppingTime F (firstAbove Y a) := by
  letI : F.IsRightContinuous := M.rightContinuous
  have hn (t : ℝ≥0) (A : Set Ω) (hA : P A = 0) : MeasurableSet[F t] A := by
    obtain ⟨N,hAN,hNm,hNzero⟩ := exists_measurable_superset_of_null hA
    rw [M.natural t]
    exact MeasurableSpace.le_def.mp le_sup_right _
      (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hNzero,hAN⟩)
  have he : firstAbove Y a = Kyprianou.Ch08.tauPlus Y a := by
    funext ω
    unfold firstAbove Kyprianou.Ch08.tauPlus
    congr 1
    ext t
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨s,hs,hY,rfl⟩; exact ⟨s,hs,rfl,hY⟩
    · rintro ⟨s,hs,rfl,hY⟩; exact ⟨s,hs,hY,rfl⟩
  rw [he]
  exact Kyprianou.Ch08.StageB.strictPassageStoppingTimeWithPastNullSetsV1 P F Y a
    (fun s t hst => (hYa s).mono (F.mono hst) le_rfl) hn hYr
