-- Prove2me | Definitions.hex_7e.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisCmOrder
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisCmOrder
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:57.857805+00:00
-- url     : https://prove2.me/theorems/7ec841f4-29f6-5cde-9dbc-b401036116fa
-- title:
--   Exists Local Basis Cm Order
-- statement:
--   Definitions and structural lemmas for Exists Local Basis Cm Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsLocalBasisCmOrder.lean

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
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


