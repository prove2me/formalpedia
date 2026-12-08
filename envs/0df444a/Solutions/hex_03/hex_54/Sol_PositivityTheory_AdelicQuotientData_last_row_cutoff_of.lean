-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.last_row_cutoff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:42:22.813108+00:00
-- url     : https://prove2.me/submissions/e6a95fd8-fdef-45fd-ab5b-46e5282fa089

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8f.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportEtaOf
import Definitions.hex_16.hex_c3.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LastRowCutoffOf
import Theorems.hex_1a.hex_8a.Thm_GlobalTheory_CompanionTheory_CutOff_exists_cut
import Theorems.hex_a9.hex_5e.Thm_GlobalTheory_VolHeckeCompare_exists_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.AdelicQuotientData
namespace PositivityTheory.AdelicQuotientData
theorem _root_.solution : jumpWindows.S4 → jumpWindows.S8 → jumpWindows.G0 → LastRowCutoff := @GlobalTheory.CompanionTheory.CutOff.exists_cut
end PositivityTheory.AdelicQuotientData
