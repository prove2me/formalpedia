-- Prove2me | Definitions.hex_5b.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstantsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstantsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:06:50.882824+00:00
-- url     : https://prove2.me/theorems/5bbbdc23-2779-4c04-9e2c-d830383ee666
-- title:
--   Derivation Vanishing Constants Statement
-- statement:
--   Definitions and structural lemmas for Derivation Vanishing Constants Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstantsStatement.lean

import Mathlib
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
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


