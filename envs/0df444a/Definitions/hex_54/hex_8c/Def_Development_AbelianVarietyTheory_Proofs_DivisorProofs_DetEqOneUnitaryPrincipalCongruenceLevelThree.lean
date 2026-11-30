-- Prove2me | Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqOneUnitaryPrincipalCongruenceLevelThree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqOneUnitaryPrincipalCongruenceLevelThree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:36:46.640798+00:00
-- url     : https://prove2.me/theorems/548c58f2-25b1-5dd1-bb94-7ee57e20694b
-- title:
--   Det Eq One Unitary Principal Congruence Level Three
-- statement:
--   Definitions and structural lemmas for Det Eq One Unitary Principal Congruence Level Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetEqOneUnitaryPrincipalCongruenceLevelThree.lean

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD Polynomial
namespace GlobalTheory.UnitaryCongruenceDet
noncomputable section
def ccHom (E : Type) [Field E] [NumberField E] [IsCMField E] : E →+* E :=
  (IsCMField.complexConj E : E →+* E)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end
end GlobalTheory.UnitaryCongruenceDet


