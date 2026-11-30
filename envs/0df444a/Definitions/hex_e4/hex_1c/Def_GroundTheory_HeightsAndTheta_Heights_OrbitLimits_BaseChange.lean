-- Prove2me | Definitions.hex_e4.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChange
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:39:40.392149+00:00
-- url     : https://prove2.me/theorems/e41ce633-0448-4413-b8ec-025cc7ab3273
-- title:
--   Base Change
-- statement:
--   Definitions and structural lemmas for Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/BaseChange.lean

import Mathlib
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_5a.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChangeMinimal
import Definitions.hex_3b.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsBaseChangeRelabel
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContracted
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver)
noncomputable section
universe u u' v w
namespace BaseChange
variable {F : Type*} [Field F] {F' : Type*} [Field F'] [Algebra F F'] {K : Type*} [Fintype K]
  {ι : K → Type*} [∀ k, Fintype (ι k)]
end BaseChange
open BaseChange
end
end GroundTheory.Heights₂.Heights.Targets


