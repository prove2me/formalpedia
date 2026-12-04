-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.locVanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:59:02.354111+00:00
-- url     : https://prove2.me/submissions/31dda682-f0a7-4d3b-bb98-89afebde39db

import Definitions.hex_ed.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocVanishOf
import Definitions.hex_65.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalChangeOfVariables
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
import Definitions.hex_c8.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_QuotVanishL
import Theorems.hex_2f.hex_5d.Thm_PositivityTheory_Rg_BcB_CV_quotVanishL
import Theorems.hex_2d.hex_99.Thm_GlobalTheory_CompanionTheory_LocVan_locVanish_of
import Theorems.hex_f4.hex_4d.Thm_GlobalTheory_CompanionTheory_LocVan_nilChange_of_flag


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
namespace PositivityTheory.Rg.BcB.CV
theorem _root_.solution : LocVanish := GlobalTheory.CompanionTheory.LocVan.locVanish_of GlobalTheory.CompanionTheory.LocVan.nilChange_of_flag quotVanishL
end PositivityTheory.Rg.BcB.CV
