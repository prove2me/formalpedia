-- Prove2me | solution 1 for GlobalTheory.OneFunctional.RowWeights.hw_big_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:35:08.507439+00:00
-- url     : https://prove2.me/submissions/2a856067-d5b9-40fc-b5a8-1932ef53de6e

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadRowWeights
import Theorems.hex_1e.hex_12.Thm_GlobalTheory_OneFunctional_RowWeights_bigPar_pairwise
import Theorems.hex_b9.hex_21.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MinorOrderedEntries_hw_big


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.RowWeights
variable {S : Sizes}
namespace GlobalTheory.OneFunctional.RowWeights
theorem _root_.solution (Q : Entries S) (hQ : Q.Good) {i j : ℕ} (hij : i ≤ j) (hj : j < Q.bigPar.length) :
    hw Q.bigPar j ≤ hw Q.bigPar i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine le_trans ?_ (ih (by omega))
    have h1 := hw_big Q hQ j (by omega)
    have h2 := hw_big Q hQ (j + 1) hj
    have h3 : Q.bigPar[j] > Q.bigPar[j + 1] :=
      List.pairwise_iff_getElem.1 (bigPar_pairwise Q hQ) j (j + 1) (by omega) hj (by omega)
    have h4 : (hw Q.bigPar (j + 1) : ℚ) < hw Q.bigPar j + 1 := by
      rw [h1, h2]; push_cast; linarith
    have h5 : hw Q.bigPar (j + 1) < hw Q.bigPar j + 1 := by exact_mod_cast h4
    omega
end GlobalTheory.OneFunctional.RowWeights
