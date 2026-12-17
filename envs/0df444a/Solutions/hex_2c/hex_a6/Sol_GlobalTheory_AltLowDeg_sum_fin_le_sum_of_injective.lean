-- Prove2me | solution 1 for GlobalTheory.AltLowDeg.sum_fin_le_sum_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:49:01.941262+00:00
-- url     : https://prove2.me/submissions/26811dbf-be8c-471b-ad22-98eb66bca4d4

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegree
import Theorems.hex_e0.hex_18.Thm_GlobalTheory_AltLowDeg_sum_range_le_sum_of_card
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.AltLowDeg
namespace GlobalTheory.AltLowDeg
theorem _root_.solution {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) :
    ∑ i : Fin n, (i : ℕ) ≤ ∑ i, f i := by
  have h := sum_range_le_sum_of_card n (Finset.univ.image f)
    (by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin])
  rw [Finset.sum_image (fun x _ y _ h => hf h)] at h
  rwa [Fin.sum_univ_eq_sum_range (fun i => i) n]
end GlobalTheory.AltLowDeg
