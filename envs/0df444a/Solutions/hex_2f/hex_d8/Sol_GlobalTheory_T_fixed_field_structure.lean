-- Prove2me | solution 1 for GlobalTheory.T.fixed_field_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:40.904122+00:00
-- url     : https://prove2.me/submissions/36350368-c8b9-4a32-a8df-72f11dc9f5bd

import Mathlib
import Definitions.hex_3b.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedFieldStructure
import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_51.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedFieldStructureStatement
import Theorems.hex_bc.hex_5c.Thm_GlobalTheory_CompanionTheory_FixedPointsCM_fixedK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.FixedK := by
  first | exact @GlobalTheory.CompanionTheory.FixedPointsCM.fixedK | exact GlobalTheory.CompanionTheory.FixedPointsCM.fixedK | (intros; apply GlobalTheory.CompanionTheory.FixedPointsCM.fixedK <;> assumption)
end _root_.GlobalTheory.T
