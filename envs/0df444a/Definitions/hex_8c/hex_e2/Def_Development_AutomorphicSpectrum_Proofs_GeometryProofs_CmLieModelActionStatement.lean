-- Prove2me | Definitions.hex_8c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmLieModelActionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmLieModelActionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:22:18.067779+00:00
-- url     : https://prove2.me/theorems/8ce25d31-4a1d-5050-ab2c-d48c0787ace9
-- title:
--   Cm Lie Model Action Statement
-- statement:
--   Definitions and structural lemmas for Cm Lie Model Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmLieModelActionStatement.lean

import Mathlib
import Definitions.hex_2c.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmLieModelAction
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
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


