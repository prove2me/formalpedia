-- Prove2me | Definitions.hex_ca.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodConstExt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodConstExt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:30:20.530703+00:00
-- url     : https://prove2.me/theorems/ca071c55-faee-5201-9460-5edd0156505c
-- title:
--   Period Const Ext
-- statement:
--   Definitions and structural lemmas for Period Const Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodConstExt.lean

import Mathlib
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_98.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodOverRingRestrictFamilyClassStatement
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
namespace GlobalTheory.AnPer
end GlobalTheory.AnPer


