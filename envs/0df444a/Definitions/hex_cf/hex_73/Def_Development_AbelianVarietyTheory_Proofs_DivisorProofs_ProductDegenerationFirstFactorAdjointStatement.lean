-- Prove2me | Definitions.hex_cf.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegenerationFirstFactorAdjointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegenerationFirstFactorAdjointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:40:52.28904+00:00
-- url     : https://prove2.me/theorems/cf73a159-be8c-5b2b-b8a7-a2376add75e2
-- title:
--   Product Degeneration First Factor Adjoint Statement
-- statement:
--   Definitions and structural lemmas for Product Degeneration First Factor Adjoint Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDegenerationFirstFactorAdjointStatement.lean

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegenerationFirstFactorAdjoint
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


