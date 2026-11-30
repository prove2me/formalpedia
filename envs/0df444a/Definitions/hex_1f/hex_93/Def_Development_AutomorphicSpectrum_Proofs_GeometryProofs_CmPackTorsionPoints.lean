-- Prove2me | Definitions.hex_1f.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackTorsionPoints
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackTorsionPoints
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:35:55.470282+00:00
-- url     : https://prove2.me/theorems/1f93d410-efac-586f-95b8-4b257f7c8883
-- title:
--   Cm Pack Torsion Points
-- statement:
--   Definitions and structural lemmas for Cm Pack Torsion Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackTorsionPoints.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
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


