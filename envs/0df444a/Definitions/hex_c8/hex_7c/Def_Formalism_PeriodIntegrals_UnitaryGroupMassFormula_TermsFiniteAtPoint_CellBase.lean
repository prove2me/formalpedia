-- Prove2me | Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:51:20.716355+00:00
-- url     : https://prove2.me/theorems/c87c9706-bad0-55a8-8993-aba3ba60099d
-- title:
--   Cell Base
-- statement:
--   Definitions and structural lemmas for Cell Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBase.lean

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E]
def Intg {m n : Type*} (d : 𝓞 E) (M : Matrix m n E) : Prop :=
  ∃ M' : Matrix m n (𝓞 E), M'.map (algebraMap (𝓞 E) E) = (algebraMap (𝓞 E) E d) • M
section Uni
variable {K : Type*} [Field K] {k : ℕ}
end Uni
end PI.TermsAtPtFiniteW.CellW


