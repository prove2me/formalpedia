-- Prove2me | Definitions.hex_85.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstDeRhamHomologyProjectiveOverTensorIntegers
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstDeRhamHomologyProjectiveOverTensorIntegers
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:00:04.419293+00:00
-- url     : https://prove2.me/theorems/85fa40a3-496c-5459-ba13-91ae53e4eeb4
-- title:
--   First De Rham Homology Projective Over Tensor Integers
-- statement:
--   Definitions and structural lemmas for First De Rham Homology Projective Over Tensor Integers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstDeRhamHomologyProjectiveOverTensorIntegers.lean

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_06.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveCharZeroTensorRingOfIntegersStatement
import Definitions.hex_71.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveReductionOfFlatLiftStatement
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatLiftModPSqPerfectFieldStatement
import Definitions.hex_2c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalFiniteFreeReducesToDeRhamStatement
import Definitions.hex_97.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCohomologyProjectiveModuleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CrysProj
end GlobalTheory.CrysProj


