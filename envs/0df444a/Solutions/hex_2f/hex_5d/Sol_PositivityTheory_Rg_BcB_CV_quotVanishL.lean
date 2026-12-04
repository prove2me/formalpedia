-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.quotVanishL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T04:22:55.319627+00:00
-- url     : https://prove2.me/submissions/bc32d10d-9b43-45da-818d-b5362e753cae

import Definitions.hex_ed.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocVanishOf
import Definitions.hex_65.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalChangeOfVariables
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
import Definitions.hex_c8.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_QuotVanishL
import Theorems.hex_f4.hex_56.Thm_GlobalTheory_CompanionTheory_LocVan_quotVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV
theorem solution : GlobalTheory.CompanionTheory.LocVan.QuotVanish := by
  exact GlobalTheory.CompanionTheory.LocVan.quotVanish
