-- Prove2me | Definitions.hex_ce.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFramedPointOfLieEigenbasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFramedPointOfLieEigenbasisStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:20.552198+00:00
-- url     : https://prove2.me/theorems/ceea93a6-fe26-5451-8d9d-e753cf299510
-- title:
--   Exists Framed Point Of Lie Eigenbasis Statement
-- statement:
--   Definitions and structural lemmas for Exists Framed Point Of Lie Eigenbasis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFramedPointOfLieEigenbasisStatement.lean

import Mathlib
import Definitions.hex_e2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFramedPointOfLieEigenbasis
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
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


