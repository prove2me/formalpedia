-- Prove2me | solution 1 for GlobalTheory.Harm.colDer_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:01.312269+00:00
-- url     : https://prove2.me/submissions/b872ee96-beae-4354-ae76-2d1b78ce0559

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (k l : κ) (P : Poly R T p q κ) :
    colDer R p q t k l P = ∑ a, X (xVar t a k) * pderiv (xVar t a l) P -
      ∑ b, X (yVar t b l) * pderiv (yVar t b k) P := by
  have h {ι : Type} (S : Finset ι) (D : ι → Derivation R (Poly R T p q κ) (Poly R T p q κ)) :
      (∑ i ∈ S, D i) P = ∑ i ∈ S, D i P := by
    rw [← Finset.sum_apply]
    exact congrFun (map_sum Derivation.coeFnAddMonoidHom D S) P
  simp [colDer, h]
end GlobalTheory.Harm
