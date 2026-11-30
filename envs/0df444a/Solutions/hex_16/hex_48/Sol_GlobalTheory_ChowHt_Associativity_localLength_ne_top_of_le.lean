-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.localLength_ne_top_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:27:00.807658+00:00
-- url     : https://prove2.me/submissions/2f4f85e2-6076-48d8-ab28-8e1957b9b078

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
import Theorems.hex_06.hex_04.Thm_GlobalTheory_ChowHt_Associativity_localLength_eq_zero
import Theorems.hex_75.hex_bb.Thm_GlobalTheory_ChowHt_localLength_ne_top
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk



set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {R : Type} [CommRing R]
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution [IsNoetherianRing R] {J I Q : Ideal R} [Q.IsPrime]
    (hQ : Q ∈ J.minimalPrimes) (hJ : J ≤ I) : localLength I Q ≠ ⊤ := by
  by_cases h : I ≤ Q
  · exact localLength_ne_top ⟨⟨inferInstance, h⟩, fun R' hR hle => hQ.2 ⟨hR.1, hJ.trans hR.2⟩ hle⟩
  · rw [localLength_eq_zero h]
    simp
end GlobalTheory.ChowHt.Associativity
