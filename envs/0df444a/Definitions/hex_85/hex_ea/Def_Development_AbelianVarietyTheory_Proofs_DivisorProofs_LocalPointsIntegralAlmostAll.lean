-- Prove2me | Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:59:28.332974+00:00
-- url     : https://prove2.me/theorems/85ea6e32-f462-5e1c-b868-794a28e5e1b1
-- title:
--   Local Points Integral Almost All
-- statement:
--   Definitions and structural lemmas for Local Points Integral Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPointsIntegralAlmostAll.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralPropertiesStatement
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootOfUnitary
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.LocRatPt
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.LocRatPt


