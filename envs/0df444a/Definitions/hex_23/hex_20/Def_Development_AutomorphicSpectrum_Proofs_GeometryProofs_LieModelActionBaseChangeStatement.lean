-- Prove2me | Definitions.hex_23.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelActionBaseChangeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelActionBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:59.629373+00:00
-- url     : https://prove2.me/theorems/232085fe-c014-5512-a35a-e477ca120cd5
-- title:
--   Lie Model Action Base Change Statement
-- statement:
--   Definitions and structural lemmas for Lie Model Action Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelActionBaseChangeStatement.lean

import Mathlib
import Definitions.hex_6e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelActionBaseChange
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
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


