-- Prove2me | solution 1 for GlobalTheory.SubstMod.order_prod_sub_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:50:55.029338+00:00
-- url     : https://prove2.me/submissions/ff213b0d-f5c5-4e39-8156-c6c8e9b83d2f

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_18.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderProdSubProd
import Definitions.hex_1e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesSubstCoeffSubMemIdeal
import Theorems.hex_85.hex_40.Thm_GlobalTheory_OrderProductDifference_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.SubstMod
namespace GlobalTheory.SubstMod
theorem _root_.solution {R τ ι : Type} [CommRing R] (s : Finset ι)
    (a b : ι → MvPowerSeries τ R) (k : ι → ℕ)
    (ha : ∀ i ∈ s, (k i : ℕ∞) ≤ (a i).order) (hb : ∀ i ∈ s, (k i : ℕ∞) ≤ (b i).order)
    (hab : ∀ i ∈ s, (k i : ℕ∞) + 1 ≤ (a i - b i).order) :
    (∑ i ∈ s, (k i : ℕ∞)) + 1 ≤ (∏ i ∈ s, a i - ∏ i ∈ s, b i).order := by
  first
  | exact @_root_.GlobalTheory.OrderProductDifference.target
  | exact _root_.GlobalTheory.OrderProductDifference.target
  | (apply _root_.GlobalTheory.OrderProductDifference.target <;> assumption)
  | (intros; apply _root_.GlobalTheory.OrderProductDifference.target <;> assumption)
  | (intros; apply @_root_.GlobalTheory.OrderProductDifference.target <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.OrderProductDifference.target ..)
end GlobalTheory.SubstMod
