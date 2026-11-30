-- Prove2me | solution 1 for GlobalTheory.Hk.eq_of_coef_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:45.989111+00:00
-- url     : https://prove2.me/submissions/81a55b53-2ea5-472f-8eb9-e6431c6aadc3

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1InterGamma0ModularFormHasSumQExpansionStatement
import Definitions.hex_64.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormGamma1InterGamma0ExtQExpansionCoeff
import Theorems.hex_67.hex_2b.Thm_GlobalTheory_T_gamma1InterGamma0_modularForm_hasSum_qExpansion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk
namespace GlobalTheory.Hk
theorem _root_.solution : ∀ (N l : ℕ) (k : ℤ), 0 < N → ∀ f g : ModularForm (GlobalTheory.Hk.lev N l) k,
    (∀ n, GlobalTheory.Hk.coef ⇑f n = GlobalTheory.Hk.coef ⇑g n) → f = g := by
  intro N l k hN f g h
  ext τ
  have hf := GlobalTheory.T.gamma1InterGamma0_modularForm_hasSum_qExpansion N l k hN f τ
  have hg := GlobalTheory.T.gamma1InterGamma0_modularForm_hasSum_qExpansion N l k hN g τ
  simp_rw [h] at hf
  exact hf.unique hg
end GlobalTheory.Hk
