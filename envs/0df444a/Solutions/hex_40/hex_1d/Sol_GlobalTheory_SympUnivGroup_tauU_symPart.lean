-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.tauU_symPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:42.433214+00:00
-- url     : https://prove2.me/submissions/49142226-e782-495b-8d18-21476b2cd88f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) : tauU (symPart A) = A := by
  ext i j
  have hij : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  simp [tauU, symPart, hij]
end GlobalTheory.SympUnivGroup
