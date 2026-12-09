-- Prove2me | Definitions.hex_3c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentPhiAdditiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentPhiAdditiveStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T18:51:02.732732+00:00
-- url     : https://prove2.me/theorems/3ca1a2ac-6128-5049-8327-bcfb006c1729
-- title:
--   Group Lift Tangent Phi Additive Statement
-- statement:
--   Definitions and structural lemmas for Group Lift Tangent Phi Additive Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupLiftTangentPhiAdditiveStatement.lean

import Mathlib
import Definitions.hex_d3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentPhiAdditive
import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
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


