-- Prove2me | Definitions.hex_77.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointsTranslationFamilyChartsThickeningsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointsTranslationFamilyChartsThickeningsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:59:24.880971+00:00
-- url     : https://prove2.me/theorems/7740e19b-ff60-5938-8ae0-265c9006b7e0
-- title:
--   Exists Points Translation Family Charts Thickenings Statement
-- statement:
--   Definitions and structural lemmas for Exists Points Translation Family Charts Thickenings Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointsTranslationFamilyChartsThickeningsStatement.lean

import Mathlib
import Definitions.hex_16.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointsTranslationFamilyChartsThickenings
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


