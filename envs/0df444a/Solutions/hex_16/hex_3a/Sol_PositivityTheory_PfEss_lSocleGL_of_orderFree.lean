-- Prove2me | solution 1 for PositivityTheory.PfEss.lSocleGL_of_orderFree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:09:52.265034+00:00
-- url     : https://prove2.me/submissions/399f547d-f375-4ea9-a004-d8b4a665bba3

import Mathlib
import Definitions.hex_9a.hex_5a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_EssSquareIntegrableSegmentsOfLit
import Definitions.hex_dc.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFreeStatement
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_6e.hex_00.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_EssSquareIntegrableSegmentsMain2
import Theorems.hex_2b.hex_6b.Thm_GlobalTheory_T_langlands_socle_of_order_free
import Theorems.hex_b7.hex_5a.Thm_GlobalTheory_T_local_langlands_of_irreducible_admissible
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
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
theorem solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hO : Zc.LOrderFree k) : Zc.LSocleGL k := by
  exact GlobalTheory.T.langlands_socle_of_order_free PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top (GlobalTheory.T.local_langlands_of_irreducible_admissible PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top) hO
