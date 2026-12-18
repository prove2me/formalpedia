-- Prove2me | Definitions.hex_50.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOmegaComparisonNearZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOmegaComparisonNearZeroStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:07:24.528699+00:00
-- url     : https://prove2.me/theorems/503da593-1bfe-5e7a-9fb5-dee2d9b2cfc6
-- title:
--   Exists Omega Comparison Near Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Omega Comparison Near Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOmegaComparisonNearZeroStatement.lean

import Mathlib
import Definitions.hex_05.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOmegaComparisonNearZero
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


