-- Prove2me | Definitions.hex_9f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentUniqueness
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentUniqueness
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T20:48:21.421052+00:00
-- url     : https://prove2.me/theorems/9f4c2bfc-d50c-5493-8081-a811fccb9574
-- title:
--   Group Lift Tangent Uniqueness
-- statement:
--   Definitions and structural lemmas for Group Lift Tangent Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupLiftTangentUniqueness.lean

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_97.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentPhiLinearStatement
import Definitions.hex_3c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentPhiAdditiveStatement
import Definitions.hex_73.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionDualNumberPointEqConstantCharZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ConstDeform
end GlobalTheory.ConstDeform


