-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.CellW.up_adj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:40:15.517321+00:00
-- url     : https://prove2.me/submissions/0af6b422-bbb1-414d-a40c-ee1d0f01ddd4

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
import Theorems.hex_4d.hex_d0.Thm_PI_TermsAtPtFiniteW_CellW_up_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E]
variable {K : Type*} [Field K] {k : ℕ}
namespace PI.TermsAtPtFiniteW.CellW
theorem _root_.solution {A : Matrix (Fin k) (Fin k) K} (hA : IsUpUni A) : A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, up_det hA, one_smul]
end PI.TermsAtPtFiniteW.CellW
