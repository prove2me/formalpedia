-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.CV.pf_LocTor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:45:17.227408+00:00
-- url     : https://prove2.me/submissions/bda5a8d2-3338-4718-8f1b-16f172197bb2

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerLocalUnitaryCommOfSeparable
import Definitions.hex_97.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PLocTor
import Theorems.hex_61.hex_3e.Thm_PositivityTheory_Rg_BcB_CV_LocalTorus_comm
import Theorems.hex_33.hex_0d.Thm_GlobalTheory_CompanionTheory_LocVan_continuous_thC
import Theorems.hex_92.hex_d6.Thm_GlobalTheory_CompanionTheory_LocVan_isClosed_twCent
import Theorems.hex_2f.hex_82.Thm_GlobalTheory_CompanionTheory_LocVan_locallyCompact_GL
import Theorems.hex_0d.hex_8a.Thm_GlobalTheory_CompanionTheory_LocVan_secondCountable_GL
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.Rg.Tf.Loc
namespace PositivityTheory.Rg.BcB.CV
theorem _root_.solution : PositivityTheory.Rg.BcB.CV.LocTor := by
  intro n d hs
  exact ⟨GlobalTheory.CompanionTheory.LocVan.isClosed_twCent d, PositivityTheory.Rg.BcB.CV.LocalTorus.comm n d hs,
    GlobalTheory.CompanionTheory.LocVan.continuous_thC, GlobalTheory.CompanionTheory.LocVan.locallyCompact_GL n, GlobalTheory.CompanionTheory.LocVan.secondCountable_GL n⟩
end PositivityTheory.Rg.BcB.CV
