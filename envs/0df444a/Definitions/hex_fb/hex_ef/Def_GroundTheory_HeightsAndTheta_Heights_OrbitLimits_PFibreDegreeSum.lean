-- Prove2me | Definitions.hex_fb.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreDegreeSum
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreDegreeSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T22:58:13.530978+00:00
-- url     : https://prove2.me/theorems/fbeffb97-3364-5707-9e56-7ca3892f62ac
-- title:
--   PFibre Degree Sum
-- statement:
--   Definitions and structural lemmas for PFibre Degree Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PFibreDegreeSum.lean

import Mathlib
import Definitions.hex_6c.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDegreeFibre
import Definitions.hex_06.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Assembly
import Definitions.hex_7e.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_WeightedHomogeneousComponentMap
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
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
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
section Generic
open NumbersDVR
end Generic
open ReciprocityTheory.ChartRestriction.G
end
end GroundTheory.Heights₂.Heights.Targets


