-- Prove2me | solution 2 for GlobalTheory.JumpSets.jumpUnion_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:42.922558+00:00
-- url     : https://prove2.me/submissions/4bbb87ba-8e5b-40dd-b57b-3ad431281402

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}
theorem solution : JW D true j ρ = cloudJ D j ρ ∪ lowJ D j ρ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
