-- Prove2me | Definitions.hex_b3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataMumfordSideGeneratorValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataMumfordSideGeneratorValuesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:08:24.098674+00:00
-- url     : https://prove2.me/theorems/b3873e43-bb33-5218-8785-227c31d81d79
-- title:
--   Tensor Data Mumford Side Generator Values Statement
-- statement:
--   Definitions and structural lemmas for Tensor Data Mumford Side Generator Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataMumfordSideGeneratorValuesStatement.lean

import Mathlib
import Definitions.hex_fc.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataMumfordSideGeneratorValues
import Mathlib
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfMulComp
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


