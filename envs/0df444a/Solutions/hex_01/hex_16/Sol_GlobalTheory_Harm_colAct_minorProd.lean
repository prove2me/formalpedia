-- Prove2me | solution 1 for GlobalTheory.Harm.colAct_minorProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:48:59.421334+00:00
-- url     : https://prove2.me/submissions/e5922f09-62c2-4367-9c53-949c8b13086e

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_01.hex_2b.Thm_GlobalTheory_Harm_colSubst_minorProd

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
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (g : T → GL κ R) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    colAct R T p q κ g (minorProd c c' ε φ) =
      minorProd c c' (fun t a => covecAct (g t) (ε t a)) (fun t b => vecAct (g t) (φ t b)) :=
  colSubst_minorProd _ _ _ _ _ _
end GlobalTheory.Harm
