-- Prove2me | solution 1 for GlobalTheory.UnitaryCongruenceDet.cc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:53:42.334398+00:00
-- url     : https://prove2.me/submissions/7e3127e5-183d-4abe-b14c-6c172631ccc1

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqOneUnitaryPrincipalCongruenceLevelThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD Polynomial
open GlobalTheory GlobalTheory.UnitaryCongruenceDet
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.UnitaryCongruenceDet
theorem _root_.solution (x : E) : cc x = ccHom E x := rfl
end GlobalTheory.UnitaryCongruenceDet
