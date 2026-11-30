-- Prove2me | solution 1 for GlobalTheory.SkewTrace.coe_mem_coeIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:13:02.563666+00:00
-- url     : https://prove2.me/submissions/36b4b2c7-1eb4-4def-9157-ea230a48656b

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_70.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SkewTrace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation "cj" => IsCMField.complexConj E
namespace GlobalTheory.SkewTrace
theorem _root_.solution {P : Ideal (𝓞 E)} {a : 𝓞 E} (ha : a ∈ P) : (a : E) ∈ (P : FractionalIdeal (𝓞 E)⁰ E) :=
  FractionalIdeal.mem_coeIdeal_of_mem _ ha
end GlobalTheory.SkewTrace
