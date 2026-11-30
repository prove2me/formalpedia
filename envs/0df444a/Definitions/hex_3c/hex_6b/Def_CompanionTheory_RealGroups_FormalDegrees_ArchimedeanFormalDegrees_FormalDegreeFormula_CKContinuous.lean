-- Prove2me | Definitions.hex_3c.hex_6b.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CKContinuous
-- name    : CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CKContinuous
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T16:00:03.117779+00:00
-- url     : https://prove2.me/theorems/3c6b1151-e2ab-578b-a906-1ca498f89868
-- title:
--   CKContinuous
-- statement:
--   Definitions and structural lemmas for CKContinuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/FormalDegreeFormula/CKContinuous.lean

import Definitions.hex_fc.hex_83.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_ModelFunctionsMultiply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
namespace CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
abbrev CPair (ε : Fin n → Bool) : Type := {p : Fin n × Fin n // p.1 < p.2 ∧ ε p.1 = ε p.2}
end CompanionTheory.RgFd


