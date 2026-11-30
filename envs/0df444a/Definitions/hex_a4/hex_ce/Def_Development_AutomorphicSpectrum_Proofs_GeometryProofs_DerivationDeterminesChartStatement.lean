-- Prove2me | Definitions.hex_a4.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChartStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChartStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:24:08.947095+00:00
-- url     : https://prove2.me/theorems/a4ce40bf-6442-4632-9f8a-b71132c308db
-- title:
--   Derivation Determines Chart Statement
-- statement:
--   Definitions and structural lemmas for Derivation Determines Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChartStatement.lean

import Mathlib
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric


