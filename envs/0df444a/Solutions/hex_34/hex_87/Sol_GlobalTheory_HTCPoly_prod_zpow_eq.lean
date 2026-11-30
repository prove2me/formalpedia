-- Prove2me | solution 1 for GlobalTheory.HTCPoly.prod_zpow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:59.161313+00:00
-- url     : https://prove2.me/submissions/8a57b42c-c24d-4fa9-a3e3-964c3e134f3d

import Mathlib
import Definitions.hex_4d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateWeightGradedStatement
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishAtHodgeTateCocharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.HTCPoly
namespace GlobalTheory.HTCPoly
theorem _root_.solution {ι G : Type} [CommGroup G] (u : G) (s : Finset ι) (a : ι → ℤ) :
    ∏ i ∈ s, u ^ a i = u ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]
end GlobalTheory.HTCPoly
