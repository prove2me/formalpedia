-- Prove2me | Definitions.hex_9a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensePointsRegularBoundedValues
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensePointsRegularBoundedValues
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:39:51.757097+00:00
-- url     : https://prove2.me/theorems/9a95005e-79c1-593b-80e5-70a45cff8f5c
-- title:
--   Dense Points Regular Bounded Values
-- statement:
--   Definitions and structural lemmas for Dense Points Regular Bounded Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensePointsRegularBoundedValues.lean

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherCoordinatesSInfRootsOfUnityEqBot
import Definitions.hex_2d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootLeMaxOneSumNormCoeff
import Definitions.hex_f8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricRootLe
import Definitions.hex_38.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseFromSpecImageOfSInfAsIdealEqBot
import Definitions.hex_76.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedFromSpecOfIsMaximal
import Definitions.hex_9f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportSumLogMaxOneAdicAbv
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WAddLeMax
import Definitions.hex_c2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeRestrictAffineOpen
import Definitions.hex_0e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermTopStalkClosedPointTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
namespace GlobalTheory
end GlobalTheory


