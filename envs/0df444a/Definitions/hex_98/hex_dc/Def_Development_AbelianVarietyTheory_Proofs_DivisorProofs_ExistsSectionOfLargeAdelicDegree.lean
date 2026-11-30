-- Prove2me | Definitions.hex_98.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfLargeAdelicDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfLargeAdelicDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:05:07.690242+00:00
-- url     : https://prove2.me/theorems/98dc9cae-6e0c-5b3d-b53a-916c5045d3a5
-- title:
--   Exists Section Of Large Adelic Degree
-- statement:
--   Definitions and structural lemmas for Exists Section Of Large Adelic Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionOfLargeAdelicDegree.lean

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_fb.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannInequalityCofinalFunctionFieldStatement
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceLocalIndexColengthStatement
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceLocalIndexScaledUniformiserStatement
import Definitions.hex_a1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroLinearCombinationMemCommonKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Nef
variable {k F : Type} [Field k] [Field F] [Algebra k F]
end GlobalTheory.Nef


