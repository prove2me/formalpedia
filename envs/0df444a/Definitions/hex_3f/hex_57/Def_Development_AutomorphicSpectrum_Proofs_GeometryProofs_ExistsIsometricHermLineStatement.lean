-- Prove2me | Definitions.hex_3f.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIsometricHermLineStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIsometricHermLineStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:59:15.50844+00:00
-- url     : https://prove2.me/theorems/3f575be2-f0c3-5a17-90a7-ab9a9aa5522f
-- title:
--   Exists Isometric Herm Line Statement
-- statement:
--   Definitions and structural lemmas for Exists Isometric Herm Line Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIsometricHermLineStatement.lean

import Mathlib
import Definitions.hex_d5.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIsometricHermLine
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)


