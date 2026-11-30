-- Prove2me | solution 1 for GlobalTheory.T.flagUnipotentLebesgueMeasure_isHaarOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:38.551677+00:00
-- url     : https://prove2.me/submissions/fab201cc-a714-4637-a30e-18ce2cba5271

import Mathlib
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Theorems.hex_d4.hex_3e.Thm_GlobalTheory_Amp_NHaar_isHaarOn_lebN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ k r : ℕ, IsHaarOn (Nset k r) (lebN k r) := by
  first | exact @GlobalTheory.Amp.NHaar.isHaarOn_lebN | exact GlobalTheory.Amp.NHaar.isHaarOn_lebN | (intros; apply GlobalTheory.Amp.NHaar.isHaarOn_lebN <;> assumption)
end _root_.GlobalTheory.T
