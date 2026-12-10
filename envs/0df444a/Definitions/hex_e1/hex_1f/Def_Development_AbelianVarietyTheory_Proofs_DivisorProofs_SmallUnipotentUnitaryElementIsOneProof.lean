-- Prove2me | Definitions.hex_e1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnipotentUnitaryElementIsOneProof
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnipotentUnitaryElementIsOneProof
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T10:03:02.385867+00:00
-- url     : https://prove2.me/theorems/e11f1b79-9139-5f7b-a25f-6b60b106418c
-- title:
--   Small Unipotent Unitary Element Is One Proof
-- statement:
--   Definitions and structural lemmas for Small Unipotent Unitary Element Is One Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallUnipotentUnitaryElementIsOneProof.lean

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_35.hex_0d.Def_ReciprocityTheory_SemistableReduction_ShareBallA
import Definitions.hex_a4.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfA
import Definitions.hex_96.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfB
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_TraceMemPrimeOfPowMulVecMemSmul
import Definitions.hex_18.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRadicalSpanPrimeOfNcardPrimesOverEqFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped Matrix
noncomputable section
namespace GlobalTheory.SmallElement
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.SmallElement
namespace GlobalTheory.SmallElement
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.SmallElement
namespace GlobalTheory.SmallElement
end GlobalTheory.SmallElement


