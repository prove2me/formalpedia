-- Prove2me | solution 1 for GlobalTheory.DivMono.coeff_finsuppProd_eq_zero_of_degree_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:12.733374+00:00
-- url     : https://prove2.me/submissions/378dc44c-0267-4c5a-9399-6f2c89dce11d

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_c5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFinsuppProdConstFreeEqZeroOfDegreeLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.DivMono
namespace GlobalTheory.DivMono
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (σ τ : Type) (u : τ → MvPowerSeries σ R), (∀ j, constantCoeff (u j) = 0) →
      ∀ (α : τ →₀ ℕ) (β : σ →₀ ℕ), β.degree < α.degree → coeff β (α.prod fun j e => u j ^ e) = 0 := by
  intro R _ σ τ u hu α β hβ
  apply coeff_of_lt_order
  have hle : ((α.degree : ℕ) : ℕ∞) ≤ (α.prod fun j e => u j ^ e).order := by
    unfold Finsupp.prod
    refine le_trans ?_ (le_order_prod (fun j => u j ^ α j) α.support)
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => le_order_pow_of_constantCoeff_eq_zero (α j) (hu j)
  exact lt_of_lt_of_le (by exact_mod_cast hβ) hle
end GlobalTheory.DivMono
