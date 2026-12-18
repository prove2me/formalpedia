-- Prove2me | Definitions.hex_a7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateMapEquivariantIntegersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateMapEquivariantIntegersStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:52:18.42772+00:00
-- url     : https://prove2.me/theorems/a74ef09d-213e-5ad8-bf36-d77caeb3ece6
-- title:
--   Tate Map Equivariant Integers Statement
-- statement:
--   Definitions and structural lemmas for Tate Map Equivariant Integers Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateMapEquivariantIntegersStatement.lean

import Mathlib
import Definitions.hex_87.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateMapEquivariantIntegers
import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory


