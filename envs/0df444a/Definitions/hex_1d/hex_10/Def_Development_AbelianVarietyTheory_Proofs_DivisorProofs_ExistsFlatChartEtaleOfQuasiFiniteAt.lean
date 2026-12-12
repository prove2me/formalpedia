-- Prove2me | Definitions.hex_1d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatChartEtaleOfQuasiFiniteAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatChartEtaleOfQuasiFiniteAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:49:31.73376+00:00
-- url     : https://prove2.me/theorems/1d107f0a-a6dc-5088-a0fd-5b25d4ab7de6
-- title:
--   Exists Flat Chart Etale Of Quasi Finite At
-- statement:
--   Definitions and structural lemmas for Exists Flat Chart Etale Of Quasi Finite At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatChartEtaleOfQuasiFiniteAt.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleNeighbourhoodFinitePieceIsolatedPointStatement
import Definitions.hex_85.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoFinitePieceFlatConnectedChartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


