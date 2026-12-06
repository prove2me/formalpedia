-- Prove2me | solution 2 for GlobalTheory.T.unitary_irreducible_is_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:15.380565+00:00
-- url     : https://prove2.me/submissions/a59aaa3d-3e78-40fd-86f2-0115e98e420f

import Mathlib
import Definitions.hex_bf.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIrreducibleIsAdmissible
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_63.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIrreducibleIsAdmissibleStatement
import Theorems.hex_5e.hex_fd.Thm_GlobalTheory_IrrAdm_isIrrAdm_of_irred


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) π → IsIrredOn (UJset ε) π → GlobalTheory.RealInd.IsIrrAdm ε π := by
  first | exact @GlobalTheory.IrrAdm.isIrrAdm_of_irred | exact GlobalTheory.IrrAdm.isIrrAdm_of_irred | (intros; apply GlobalTheory.IrrAdm.isIrrAdm_of_irred <;> assumption)
end _root_.GlobalTheory.T
