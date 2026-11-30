-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.LJ_fun_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:38:36.051178+00:00
-- url     : https://prove2.me/submissions/a447c1cc-f62d-435e-a133-576d7e47f24b

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_ef.hex_61.Thm_GlobalTheory_MomN_MahlerProd_monoJet_add
import Theorems.hex_60.hex_28.Thm_GlobalTheory_MomN_MahlerProd_LJ_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {κ : Type} [Fintype κ]
open MvPolynomial
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution (v : κ → V) {F G : V → ℂ} (hF : ContDiff ℂ ∞ F) (hG : ContDiff ℂ ∞ G)
    (p : MvPolynomial κ ℂ) : LJ v (fun z => F z + G z) p = LJ v F p + LJ v G p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c => rw [LJ_monomial, LJ_monomial, LJ_monomial, monoJet_add v hF hG, mul_add]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]; ring
end GlobalTheory.MomN.MahlerProd
