-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorSurvivalStoppedMemV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:47:33.266956+00:00
-- url     : https://prove2.me/submissions/ae19e342-21c5-41aa-b689-add8bcff3e1e

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (T : Omega → WithTop NNReal) (hT : IsStopTime F T)
    (prior : Omega → Measure (NNReal × ExcursionMarkV2))
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hAdapt : ∀ t : NNReal, @MeasurableSet Omega (F t) ({w : Omega | prior w ∈ A} ∩ {w : Omega | T w ≤ (t : WithTop NNReal)})) :
    @MeasurableSet Omega (InformationAtStop F T) {w : Omega | T w ≠ ⊤ ∧ prior w ∈ A} := by
  have hmem : {w : Omega | T w ≠ ⊤ ∧ prior w ∈ A} ∈
      {S : Set Omega | ∀ t : NNReal,
        @MeasurableSet Omega (F t) (S ∩ {w : Omega | T w ≤ (t : WithTop NNReal)})} := by
    intro t
    have e1 : ({w : Omega | T w ≠ ⊤ ∧ prior w ∈ A} ∩ {w : Omega | T w ≤ (t : WithTop NNReal)}) =
        ({w : Omega | T w ≤ (t : WithTop NNReal)} ∩ ({w : Omega | prior w ∈ A} ∩ {w : Omega | T w ≤ (t : WithTop NNReal)})) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hne, hP⟩, hle⟩
        exact ⟨hle, hP, hle⟩
      · rintro ⟨hle, hP, _⟩
        refine ⟨⟨?_, hP⟩, hle⟩
        intro htop
        rw [htop] at hle
        have hlt : (t : WithTop NNReal) < ⊤ := WithTop.coe_lt_top _
        exact (not_le_of_gt hlt) hle
    rw [e1]
    exact (hT t).inter (hAdapt t)
  exact MeasurableSpace.measurableSet_generateFrom hmem
