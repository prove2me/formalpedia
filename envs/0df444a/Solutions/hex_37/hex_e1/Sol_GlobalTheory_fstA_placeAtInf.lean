-- Prove2me | solution 1 for GlobalTheory.fstA_placeAtInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:47:51.718874+00:00
-- url     : https://prove2.me/submissions/23381ac3-99dc-4503-bf1e-229b36580656

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_58.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormSolutionAdelicFromArchimedean

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
noncomputable section
open GlobalTheory
open Classical
variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
namespace GlobalTheory
theorem _root_.solution (a : w.Completion) : fstA F (placeAtInf F w a) = (show Ainf F from Pi.single w a) := rfl
end GlobalTheory
