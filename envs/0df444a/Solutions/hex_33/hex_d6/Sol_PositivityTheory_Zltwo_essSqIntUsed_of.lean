-- Prove2me | solution 1 for PositivityTheory.Zltwo.essSqIntUsed_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:26:06.951746+00:00
-- url     : https://prove2.me/submissions/c3edc448-13fc-467e-895e-07fb1c41b97d

import Mathlib
import Definitions.hex_b4.hex_0b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CohomologicalCsdTemperedOfUsed
import Definitions.hex_4c.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TemperedProducts_Development
import Definitions.hex_33.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Development
import Definitions.hex_38.hex_65.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_Development
import Definitions.hex_07.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TempProdUsedOf
import Theorems.hex_25.hex_50.Thm_Zl_JC_casselmanNecSq_holds
import Theorems.hex_0e.hex_ff.Thm_Zz_sqInt_isLSeg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL
open PositivityTheory PositivityTheory.Zltwo
theorem solution (hE : GlobalTheory.Published.LanglandsExhaustionGL)
    (hS : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k],
      Zc.LSocleGL k)
    (hL : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k],
      Zc.LSegExists k) : EssSqIntUsed := by
  intro k _ _ _ _ _ δ h1 hδ
  exact Zz.sqInt_isLSeg hE k (hS k) (Zl.JC.casselmanNecSq_holds k) (hL k) δ h1 hδ
