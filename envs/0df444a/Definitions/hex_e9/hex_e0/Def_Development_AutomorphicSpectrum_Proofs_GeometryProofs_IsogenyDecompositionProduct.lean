-- Prove2me | Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsogenyDecompositionProduct
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsogenyDecompositionProduct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:08:16.727997+00:00
-- url     : https://prove2.me/theorems/e9e04acf-71ec-59c5-b716-64fdda6db12f
-- title:
--   Isogeny Decomposition Product
-- statement:
--   Definitions and structural lemmas for Isogeny Decomposition Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsogenyDecompositionProduct.lean

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_78.hex_88.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder


