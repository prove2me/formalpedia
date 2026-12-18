-- Prove2me | Definitions.hex_b2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentDimsLeHeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentDimsLeHeightStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T23:57:02.972622+00:00
-- url     : https://prove2.me/theorems/b2199d88-2cfb-5564-a2af-a5ad2c817f14
-- title:
--   Cotangent Dims Le Height Statement
-- statement:
--   Definitions and structural lemmas for Cotangent Dims Le Height Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentDimsLeHeightStatement.lean

import Mathlib
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentDimsLeHeight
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


