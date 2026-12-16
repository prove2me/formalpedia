-- Prove2me | Definitions.hex_25.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegDataSecondFactorInclProjAdjointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegDataSecondFactorInclProjAdjointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:28:39.765825+00:00
-- url     : https://prove2.me/theorems/25a00644-a8b0-5cc7-bb2e-14ef15b85df6
-- title:
--   Product Deg Data Second Factor Incl Proj Adjoint Statement
-- statement:
--   Definitions and structural lemmas for Product Deg Data Second Factor Incl Proj Adjoint Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDegDataSecondFactorInclProjAdjointStatement.lean

import Mathlib
import Definitions.hex_4a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegDataSecondFactorInclProjAdjoint
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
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
open GlobalTheory.MumFam GlobalTheory.MumProd


