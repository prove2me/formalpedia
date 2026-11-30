-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.expTerm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:18.418249+00:00
-- url     : https://prove2.me/submissions/a08c9fc1-0ff0-49d8-8540-2789b501a1e9

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_b6.hex_39.Thm_GlobalTheory_PDA_mk_exp_add
import Theorems.hex_aa.hex_50.Thm_GlobalTheory_PDA_PDPoly_expTerm_of_ne
import Theorems.hex_8d.hex_4a.Thm_GlobalTheory_PDA_PDPoly_expSeq_mul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) (k : ℕ) (a b : B) :
    Q.expTerm k (a + b) = Q.expTerm k a * Q.expTerm k b := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [PDPoly.expTerm]
  · rw [Q.expTerm_of_ne hk, Q.expTerm_of_ne hk, Q.expTerm_of_ne hk, map_add]
    exact mk_exp_add _ (fun m n ↦ Q.expSeq_mul hk m n) _ _
end PDPoly
end GlobalTheory.PDA
