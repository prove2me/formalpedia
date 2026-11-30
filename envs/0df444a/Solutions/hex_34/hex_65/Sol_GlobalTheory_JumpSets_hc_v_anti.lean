-- Prove2me | solution 1 for GlobalTheory.JumpSets.hc_v_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:17.03324+00:00
-- url     : https://prove2.me/submissions/45eaa46d-00a7-4945-b997-dfca60ddde9c

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_7a.hex_cc.Thm_GlobalTheory_JumpSets_hc_u_anti
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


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
variable {R : Ranks} (P : HCParam R)
namespace GlobalTheory.JumpSets
theorem _root_.solution (a a' : Fin (R.k - 1)) (h : a.1 < a'.1) : P.v a' < P.v a := by
  have h1 := P.u_gt_v a'
  have h2 := P.v_gt_u a
  have h3 : P.u ⟨a'.1, by omega⟩ ≤ P.u ⟨a.1 + 1, by omega⟩ := by
    rcases Nat.lt_or_ge (a.1 + 1) a'.1 with h4 | h4
    · exact le_of_lt (hc_u_anti P _ _ _ _ h4)
    · have : a'.1 = a.1 + 1 := by omega
      exact le_of_eq (congrArg P.u (Fin.ext this))
  exact lt_of_lt_of_le h1 (h3.trans (le_of_lt h2))
end GlobalTheory.JumpSets
