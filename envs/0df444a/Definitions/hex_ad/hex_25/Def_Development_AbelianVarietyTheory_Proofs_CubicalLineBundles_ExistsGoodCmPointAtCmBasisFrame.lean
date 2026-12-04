-- Prove2me | Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointAtCmBasisFrame
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointAtCmBasisFrame
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:47:32.26138+00:00
-- url     : https://prove2.me/theorems/ad25fbde-4836-583a-83f7-94abd8920ef0
-- title:
--   Exists Good Cm Point At Cm Basis Frame
-- statement:
--   Definitions and structural lemmas for Exists Good Cm Point At Cm Basis Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsGoodCmPointAtCmBasisFrame.lean

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_03.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmExistsHolds
import Definitions.hex_50.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmPointLatticeDataOfAdaptedBasisStatement
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataNonemptyField
import Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SabMapCancelAndCompOver
import Definitions.hex_26.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointOfIntegralCmObjectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
namespace GlobalTheory.LamT
end GlobalTheory.LamT


