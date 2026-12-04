-- Prove2me | solution 1 for P2M_GlobalTheory_JSW_eval__hsymm_fin_82a0631be9b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:39:09.462481+00:00
-- url     : https://prove2.me/submissions/f1c7a6b6-63be-4a99-bcdf-99a57884a816

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MkSumProdHsymmMulProdOneSub
import Theorems.hex_1f.hex_9e.Thm_GlobalTheory_JSW_sum_finsuppAntidiag_univ_fin
import Theorems.hex_34.hex_7b.Thm_GlobalTheory_JSW_hsymm_fin_eq_sum_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open GlobalTheory GlobalTheory.JSW
namespace GlobalTheory.JSW
theorem _root_.solution {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) α (MvPolynomial.hsymm (Fin n) ℤ k) =
      ∑ l ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, α i ^ l i := by
  rw [hsymm_fin_eq_sum_monomial, MvPolynomial.eval₂_sum,
    ← sum_finsuppAntidiag_univ_fin k (fun l => ∏ i, α i ^ l i)]
  refine sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
end GlobalTheory.JSW
