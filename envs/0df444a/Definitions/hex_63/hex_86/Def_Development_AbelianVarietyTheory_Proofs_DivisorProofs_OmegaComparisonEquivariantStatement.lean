-- Prove2me | Definitions.hex_63.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonEquivariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonEquivariantStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T22:42:06.267047+00:00
-- url     : https://prove2.me/theorems/6386355c-5a43-5a34-b433-edeaf5776adb
-- title:
--   Omega Comparison Equivariant Statement
-- statement:
--   Definitions and structural lemmas for Omega Comparison Equivariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaComparisonEquivariantStatement.lean

import Mathlib
import Definitions.hex_e9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonEquivariant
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


