-- Prove2me | solution 1 for PositivityTheory.PfEss.essSquareIntegrableSegments_main2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:39:20.811787+00:00
-- url     : https://prove2.me/submissions/d44314f7-6de4-4a6a-ae2d-36a48e7b1f52

import Mathlib
import Definitions.hex_9a.hex_5a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_EssSquareIntegrableSegmentsOfLit
import Definitions.hex_dc.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFreeStatement
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_6e.hex_00.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_EssSquareIntegrableSegmentsMain2
import Theorems.hex_e1.hex_5c.Thm_PositivityTheory_PfEss_essSquareIntegrableSegments_main
import Theorems.hex_16.hex_3a.Thm_PositivityTheory_PfEss_lSocleGL_of_orderFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.PfEss
theorem solution (hE : GlobalTheory.Published.LanglandsExhaustionGL)
    (hF : GlobalTheory.Published.StandardFunctorsFiniteLength)
    (hO : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k], Zc.LOrderFree k)
    (hL : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k], Zc.LSegExists k)
    (hJ : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k], Zc.LSegJacquet k) : GlobalTheory.Published.EssSquareIntegrableSegments := by
  exact essSquareIntegrableSegments_main hE hF (fun k _ _ _ _ _ => lSocleGL_of_orderFree k (hO k)) hL hJ
