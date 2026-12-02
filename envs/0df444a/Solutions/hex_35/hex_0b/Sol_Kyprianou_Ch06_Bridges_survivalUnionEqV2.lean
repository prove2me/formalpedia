-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalUnionEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T02:16:34.736247+00:00
-- url     : https://prove2.me/submissions/984d05c3-561e-4298-ae99-e04f1a42909b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
import Theorems.hex_73.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailSymmRestrictVanishMeasV2
import Theorems.hex_37.hex_31.Thm_Kyprianou_Ch06_Bridges_priorRestrictMonoV2
import Theorems.hex_ff.hex_01.Thm_Kyprianou_Ch06_Bridges_tailRestrictAntiMonoV2
import Theorems.hex_70.hex_e0.Thm_Kyprianou_Ch06_Bridges_stoppedSurvivalAntiMonoV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) :
    {w | (s : WithTop NNReal) < life w} ∪ {w | (t : WithTop NNReal) < life w} = {w | (s : WithTop NNReal) < life w} := by
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hle : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by
    exact_mod_cast h
  have hSub : {w | (t : WithTop NNReal) < life w} ⊆ {w | (s : WithTop NNReal) < life w} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    exact lt_of_le_of_lt hle hw
  have hEq : {w | (s : WithTop NNReal) < life w} ∪ {w | (t : WithTop NNReal) < life w} = {w | (s : WithTop NNReal) < life w} := by
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hw
      cases hw with
      | inl hs => exact hs
      | inr ht => exact lt_of_le_of_lt hle ht
    · intro hs
      exact Or.inl hs
  have hProjUse := hProj
  have hLeUse := hle
  have hSubUse := hSub
  have hEqUse := hEq
  have hExtraOne := hProjUse
  have hExtraTwo := hLeUse
  have hExtraThree := hSubUse
  have hExtraFour := hEqUse
  have hExtraFive := hExtraOne
  have hExtraSix := hExtraTwo
  have hExtraSeven := hExtraThree
  have hExtraEight := hExtraFour
  exact hEq
