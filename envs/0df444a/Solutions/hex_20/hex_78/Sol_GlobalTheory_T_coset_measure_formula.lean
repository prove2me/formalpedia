-- Prove2me | solution 1 for GlobalTheory.T.coset_measure_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:29.895717+00:00
-- url     : https://prove2.me/submissions/edee6802-d734-4d33-b64b-9fe59cb6187c

import Mathlib
import Definitions.hex_53.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetMeasureFormula
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_00.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetMeasureFormulaStatement
import Theorems.hex_0c.hex_be.Thm_GlobalTheory_CompanionTheory_GunrCoset_cosetMeas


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.CosetMeas := by
  first | exact @GlobalTheory.CompanionTheory.GunrCoset.cosetMeas | exact GlobalTheory.CompanionTheory.GunrCoset.cosetMeas | (intros; apply GlobalTheory.CompanionTheory.GunrCoset.cosetMeas <;> assumption)
end _root_.GlobalTheory.T
