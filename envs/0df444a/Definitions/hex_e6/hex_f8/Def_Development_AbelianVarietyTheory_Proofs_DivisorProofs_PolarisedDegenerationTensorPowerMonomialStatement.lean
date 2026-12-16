-- Prove2me | Definitions.hex_e6.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedDegenerationTensorPowerMonomialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedDegenerationTensorPowerMonomialStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:04:09.91064+00:00
-- url     : https://prove2.me/theorems/e6f8f8a5-1e43-520a-95af-a9b6a2ae7d2f
-- title:
--   Polarised Degeneration Tensor Power Monomial Statement
-- statement:
--   Definitions and structural lemmas for Polarised Degeneration Tensor Power Monomial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedDegenerationTensorPowerMonomialStatement.lean

import Mathlib
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedDegenerationTensorPowerMonomial
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam


