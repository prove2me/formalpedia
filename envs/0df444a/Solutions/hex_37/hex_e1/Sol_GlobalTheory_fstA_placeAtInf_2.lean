-- Prove2me | solution 2 for GlobalTheory.fstA_placeAtInf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:41:08.673068+00:00
-- url     : https://prove2.me/submissions/7f7b4b6a-8538-41ea-a1e3-0d7daed57f6d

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
theorem solution (a : w.Completion) : fstA F (placeAtInf F w a) = (show Ainf F from Pi.single w a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
