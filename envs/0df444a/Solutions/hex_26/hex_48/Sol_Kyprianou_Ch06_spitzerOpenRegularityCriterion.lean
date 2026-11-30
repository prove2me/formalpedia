-- Prove2me | solution 1 for Kyprianou.Ch06.spitzerOpenRegularityCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:53:32.258356+00:00
-- url     : https://prove2.me/submissions/ce3707f6-28c1-4cd1-9b77-a6b07d29da50

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_6a.hex_55.Thm_Kyprianou_Ch06_spitzerMeshCore
import Theorems.hex_9f.hex_6f.Thm_Kyprianou_Ch06_openRegularAlmostSure
import Theorems.hex_9d.hex_52.Thm_Kyprianou_Ch06_meshFixedPersistence
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hNotSubordinator : ¬ IsSubordinatorProcess P X) :
    (IsRegularFor P X 0 (Set.Ioi 0) ↔
      PositiveOccupationDiverges P X) := by
  have hCore := spitzerMeshCore P X hX (Ioi 0) (Or.inl rfl)
  have hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t :=
    hX.2.2.2.2.mono fun w hw t => (hw t).1
  constructor
  · intro hReg
    apply hCore.1
    intro d hd
    have hHit := openRegularAlmostSure P X hX.1 hX.2.1 hRC hReg
    have hh := meshFixedPersistence P X hX.1 hRC hHit (d/2) (by positivity)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    · intro h
      exact bot_le
    · intro h
      apply measure_mono
      intro w hw j hj hjd
      have hlt : (j:NNReal)*h<d := hjd.trans_lt (by exact div_lt_self hd (by norm_num))
      exact le_of_not_gt (hw j hj hlt)
  · intro hDiv
    by_contra hn
    exact (hCore.2 hn).ne hDiv
