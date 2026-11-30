-- Prove2me | solution 1 for GlobalTheory.TamOne.complexConj_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:01:45.574425+00:00
-- url     : https://prove2.me/submissions/26afc380-4332-4ea6-af12-67f51748f0f1

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_56.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation3 "K⁺" => maximalRealSubfield E
attribute [local instance] galGroup_int
namespace GlobalTheory.TamOne
theorem _root_.solution : IsCMField.complexConj E * IsCMField.complexConj E = 1 :=
  AlgEquiv.ext (IsCMField.complexConj_apply_apply E)
end GlobalTheory.TamOne
