-- Prove2me | Definitions.hex_52.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsAction
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsAction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:45.508139+00:00
-- url     : https://prove2.me/theorems/522a5025-b23f-5602-be04-25cda41db483
-- title:
--   Lie Model Eigenvectors Action
-- statement:
--   Definitions and structural lemmas for Lie Model Eigenvectors Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelEigenvectorsAction.lean

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_07.hex_7b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GBridge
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
namespace GlobalTheory.CompanionTheory.Ar.Fl.Bridge
end GlobalTheory.CompanionTheory.Ar.Fl.Bridge


