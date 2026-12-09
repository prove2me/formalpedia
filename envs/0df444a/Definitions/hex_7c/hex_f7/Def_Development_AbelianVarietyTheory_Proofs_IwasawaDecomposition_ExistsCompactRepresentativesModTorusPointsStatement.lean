-- Prove2me | Definitions.hex_7c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompactRepresentativesModTorusPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompactRepresentativesModTorusPointsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T00:17:59.498797+00:00
-- url     : https://prove2.me/theorems/7cf79fa0-cba3-5db3-b353-7f0b7497152c
-- title:
--   Exists Compact Representatives Mod Torus Points Statement
-- statement:
--   Definitions and structural lemmas for Exists Compact Representatives Mod Torus Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCompactRepresentativesModTorusPointsStatement.lean

import Mathlib
import Definitions.hex_c6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompactRepresentativesModTorusPoints
import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_45.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPerHolOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.PeriodSpan


