-- Prove2me | Definitions.hex_cc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCycleExtensionTaylorPeriodOfThickeningCo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCycleExtensionTaylorPeriodOfThickeningCo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:47:40.71692+00:00
-- url     : https://prove2.me/theorems/cc79dba4-1f66-5807-b2d2-3218f67e7798
-- title:
--   Constant Cycle Extension Taylor Period Of Thickening Co
-- statement:
--   Definitions and structural lemmas for Constant Cycle Extension Taylor Period Of Thickening Co, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCycleExtensionTaylorPeriodOfThickeningCo.lean

import Mathlib
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_f6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveCrystallineBaseChangeNilpotentThickeninStatement
import Definitions.hex_fb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPeriodEqPeriodOverThickeningStatement
import Definitions.hex_2e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentOfNilpotentDividedPowersIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AnPer
end GlobalTheory.AnPer


