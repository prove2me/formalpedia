-- Prove2me | Definitions.hex_59.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSquareOfFamily
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSquareOfFamily
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:48:33.512294+00:00
-- url     : https://prove2.me/theorems/59f888c7-45a4-55ef-9145-2a8a5d718e52
-- title:
--   Lie Norm Square Of Family
-- statement:
--   Definitions and structural lemmas for Lie Norm Square Of Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieNormSquareOfFamily.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_6a.hex_52.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_LieNormSquareOfFamily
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


