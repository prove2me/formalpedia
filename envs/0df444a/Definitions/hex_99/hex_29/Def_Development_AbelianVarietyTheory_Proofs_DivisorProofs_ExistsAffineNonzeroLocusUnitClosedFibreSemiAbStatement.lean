-- Prove2me | Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNonzeroLocusUnitClosedFibreSemiAbStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNonzeroLocusUnitClosedFibreSemiAbStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:29.958746+00:00
-- url     : https://prove2.me/theorems/9929c642-3e65-541d-b42d-e14f4ec636e4
-- title:
--   Exists Affine Nonzero Locus Unit Closed Fibre Semi Ab Statement
-- statement:
--   Definitions and structural lemmas for Exists Affine Nonzero Locus Unit Closed Fibre Semi Ab Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineNonzeroLocusUnitClosedFibreSemiAbStatement.lean

import Mathlib
import Definitions.hex_9b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNonzeroLocusUnitClosedFibreSemiAb
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc


