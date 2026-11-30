-- Prove2me | Definitions.hex_bd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_HeisOpHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_HeisOpHolds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:46.82026+00:00
-- url     : https://prove2.me/theorems/bd649143-3473-56ab-8301-8bcc719dd4ce
-- title:
--   Heis Op Holds
-- statement:
--   Definitions and structural lemmas for Heis Op Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/HeisOpHolds.lean

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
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
namespace PI.TermsAtPtFiniteW.HeisW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def kap (e a : Fin r → S.V) (s : Matrix (Fin r) (Fin r) E) (v : S.V) (c : Fin r) : E :=
  -S.hT (a c) v + ∑ d, s c d * S.hT (e d) v
def nilF (e a : Fin r → S.V) (s : Matrix (Fin r) (Fin r) E) : S.V →ₗ[E] S.V :=
  ∑ c, ((S.hT (e c)).smulRight (a c) + (-(S.hT (a c)) + ∑ d, s c d • S.hT (e d)).smulRight (e c))
section Nil
variable (e a : Fin r → S.V) (s : Matrix (Fin r) (Fin r) E)
  (hiso : ∀ c d, S.hT (e c) (e d) = 0) (hea : ∀ c d, S.hT (e c) (a d) = 0)
include hiso hea
end Nil
section Form
variable (e a : Fin r → S.V) (s : Matrix (Fin r) (Fin r) E)
  (hiso : ∀ c d, S.hT (e c) (e d) = 0) (hea : ∀ c d, S.hT (e c) (a d) = 0)
  (hs : ∀ c d, s c d + star (s d c) = -S.hT (a c) (a d))
include hiso hea hs
end Form
end PI.TermsAtPtFiniteW.HeisW
namespace PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef HeisW
end PI.TermsAtPtFiniteW


