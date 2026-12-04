-- Prove2me | solution 1 for GlobalTheory.SubstMod.order_monoProd_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:42.762051+00:00
-- url     : https://prove2.me/submissions/81fbacf1-6144-4cbb-a122-876fb75cf838

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_18.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderProdSubProd
import Definitions.hex_1e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesSubstCoeffSubMemIdeal
import Theorems.hex_08.hex_30.Thm_GlobalTheory_SubstMod_order_prod_sub_prod
import Theorems.hex_41.hex_0a.Thm_GlobalTheory_SubstMod_order_pow_sub_pow
import Theorems.hex_a7.hex_27.Thm_GlobalTheory_OrderProductDifference_order_prod_sub_prod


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
theorem _root_.solution {R σ τ : Type} [CommRing R] (u l : σ → MvPowerSeries τ R)
    (hu : ∀ s, constantCoeff (u s) = 0) (hl : ∀ s, constantCoeff (l s) = 0)
    (hul : ∀ s, (2 : ℕ∞) ≤ (u s - l s).order) (α : σ →₀ ℕ) :
    (α.degree : ℕ∞) + 1 ≤
      ((α.prod fun s e => u s ^ e) - α.prod fun s e => l s ^ e).order := by
  have := order_prod_sub_prod α.support (fun s => u s ^ α s) (fun s => l s ^ α s) α
    (fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hu s))
    (fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hl s))
    (fun s _ => order_pow_sub_pow _ _ (hu s) (hl s) (hul s) _)
  rw [Finsupp.degree_apply]
  push_cast
  exact this
end GlobalTheory.SubstMod
