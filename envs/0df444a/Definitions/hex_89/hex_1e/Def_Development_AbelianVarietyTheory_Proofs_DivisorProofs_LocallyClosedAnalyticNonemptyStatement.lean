-- Prove2me | Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyClosedAnalyticNonemptyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyClosedAnalyticNonemptyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:14.688948+00:00
-- url     : https://prove2.me/theorems/891e0eb5-b2d3-5e45-a0f6-579c41eb2bf8
-- title:
--   Locally Closed Analytic Nonempty Statement
-- statement:
--   Definitions and structural lemmas for Locally Closed Analytic Nonempty Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyClosedAnalyticNonemptyStatement.lean

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyClosedAnalyticNonempty
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory


