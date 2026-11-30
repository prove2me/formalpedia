-- Prove2me | solution 1 for GlobalTheory.FN.mem_ring_of_inR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:58:34.145104+00:00
-- url     : https://prove2.me/submissions/2ea379e4-991c-4f1f-a072-d5499fb722d1

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_86.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExpUpper
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.QFam GlobalTheory.KZ
open ReciprocityTheory.ChartRestriction.L1 (DD jT)
open GlobalTheory GlobalTheory.FN
attribute [instance] Frac.fld Frac.alg
namespace GlobalTheory.FN
theorem _root_.solution {E : Subring ℂ} {f : ℍ → ℂ} (h : InR E f) : f ∈ ring E := Subring.subset_closure h
end GlobalTheory.FN
