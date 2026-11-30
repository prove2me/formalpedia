-- Prove2me | Definitions.hex_b0.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldDvrExtensionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldDvrExtensionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:18:01.113447+00:00
-- url     : https://prove2.me/theorems/b0fd522d-4e19-584b-8e0a-561943a0f752
-- title:
--   Function Field Dvr Extension Statement
-- statement:
--   Definitions and structural lemmas for Function Field Dvr Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FunctionFieldDvrExtensionStatement.lean

import Mathlib
import Definitions.hex_0c.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldDvrExtension
import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualRevDualRev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Num.HodgeModel
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)


