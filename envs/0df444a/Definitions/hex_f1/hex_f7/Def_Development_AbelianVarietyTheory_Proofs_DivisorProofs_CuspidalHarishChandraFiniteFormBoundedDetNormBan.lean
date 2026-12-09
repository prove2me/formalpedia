-- Prove2me | Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalHarishChandraFiniteFormBoundedDetNormBan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalHarishChandraFiniteFormBoundedDetNormBan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T17:52:04.746468+00:00
-- url     : https://prove2.me/theorems/f1f7609d-7507-5ea8-96f2-4742e435f46c
-- title:
--   Cuspidal Harish Chandra Finite Form Bounded Det Norm Ban
-- statement:
--   Definitions and structural lemmas for Cuspidal Harish Chandra Finite Form Bounded Det Norm Ban, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalHarishChandraFiniteFormBoundedDetNormBan.lean

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_67.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetReductionAdelicDetNormBandStatement
import Definitions.hex_47.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateGrowthSpanHarishChandraFiniteFormsStatement
import Definitions.hex_b8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingFormsGlStatement
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalRapidDecayOneSimpleRootStatement
import Definitions.hex_0b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAddInvLeOfConsecutiveRatioBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.HCF
open NumberField MeasureTheory GlobalTheory.CuspRep Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
end GlobalTheory.HCF


