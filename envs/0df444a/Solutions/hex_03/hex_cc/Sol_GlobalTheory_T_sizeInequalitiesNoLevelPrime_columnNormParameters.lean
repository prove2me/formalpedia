-- Prove2me | solution 1 for GlobalTheory.T.sizeInequalitiesNoLevelPrime_columnNormParameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:32:31.972974+00:00
-- url     : https://prove2.me/submissions/f587883f-c67b-4d11-8b3e-fde52d35b3dd

import Mathlib
import Definitions.hex_bc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SizeInequalitiesNoLevelPrimeColumnNormParameters
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_73.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SizeInequalitiesNoLevelPrimeColumnNormParametersStatement
import Theorems.hex_fc.hex_a2.Thm_GlobalTheory_CoreHt_SizeRowsRec_sizeRowsS_numRec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (CY : ℝ), HtRowsS L CY → ∀ (u : D.what₂.Word), SizeRowsS CY (numDatumOfParameters D L) (codeRec L u) := by
  first | exact @GlobalTheory.CoreHt.SizeRowsRec.sizeRowsS_numRec | exact GlobalTheory.CoreHt.SizeRowsRec.sizeRowsS_numRec | (intros; apply GlobalTheory.CoreHt.SizeRowsRec.sizeRowsS_numRec <;> assumption)
end _root_.GlobalTheory.T
