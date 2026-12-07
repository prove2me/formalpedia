-- Prove2me | solution 2 for GlobalTheory.T.cm_localDensities_productFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:03.37061+00:00
-- url     : https://prove2.me/submissions/1c8e3a06-7840-4ff7-b213-180ef3e7d6ec

import Mathlib
import Definitions.hex_47.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmLocalDensitiesProductFormula
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_6f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmLocalDensitiesProductFormulaStatement
import Theorems.hex_81.hex_ab.Thm_GlobalTheory_Proof_cm_localDensities_productFormula_densityProduct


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.DensityProduct := by
  first | exact @GlobalTheory.Proof.cm_localDensities_productFormula.densityProduct | exact GlobalTheory.Proof.cm_localDensities_productFormula.densityProduct | (intros; apply GlobalTheory.Proof.cm_localDensities_productFormula.densityProduct <;> assumption)
end _root_.GlobalTheory.T
