-- Prove2me | Definitions.hex_2c.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmLieModelAction
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmLieModelAction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:50.551128+00:00
-- url     : https://prove2.me/theorems/2c7d6eca-6635-51bf-ab97-8ab51df20263
-- title:
--   Cm Lie Model Action
-- statement:
--   Definitions and structural lemmas for Cm Lie Model Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmLieModelAction.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_99.hex_e2.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CmLieModelAction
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
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder


