-- Prove2me | Definitions.hex_98.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSliceZeroIsTayStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSliceZeroIsTayStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:22:07.714393+00:00
-- url     : https://prove2.me/theorems/989feb82-2960-5557-a980-fef45938306b
-- title:
--   Exists Slice Zero Is Tay Statement
-- statement:
--   Definitions and structural lemmas for Exists Slice Zero Is Tay Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSliceZeroIsTayStatement.lean

import Mathlib
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSliceZeroIsTay
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory


