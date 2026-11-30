-- Prove2me | solution 1 for GlobalTheory.T.exists_signsMatchBranchingCoordinate_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:50:01.33497+00:00
-- url     : https://prove2.me/submissions/bc54bc66-4a80-4388-9116-3b265a353d6d

import Mathlib
import Definitions.hex_bf.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignsMatchBranchingCoordinateEquiv
import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_3c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignsMatchBranchingCoordinateEquivStatement
import Theorems.hex_3a.hex_d4.Thm_GlobalTheory_SepReal_exists_signs_equiv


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
theorem _root_.solution : ∀ {n : ℕ} (ε : Fin (n + 1) → Bool) (ε' : Fin n → Bool), (Finset.univ.filter fun a => ε a = false).card = (Finset.univ.filter fun i => ε' i = false).card → ∃ e : Option (Fin n) ≃ Fin (n + 1), GlobalTheory.SepReal.Signs e ε ε' := by
  first | exact @GlobalTheory.SepReal.exists_signs_equiv | exact GlobalTheory.SepReal.exists_signs_equiv | (intros; apply GlobalTheory.SepReal.exists_signs_equiv <;> assumption)
end _root_.GlobalTheory.T
