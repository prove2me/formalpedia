-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.exists_isStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:46:40.634132+00:00
-- url     : https://prove2.me/submissions/40406bcf-4c23-48b2-9831-3a919ebb1bd8

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_df.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersDividedPowerPolyAlgebraAugIdeStatement
import Definitions.hex_a0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtensionStatement
import Definitions.hex_c3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAndAugmentationMapStatement
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStd
import Theorems.hex_92.hex_14.Thm_GlobalTheory_PDA_PDPoly_e_succ_mem_aug
import Theorems.hex_78.hex_78.Thm_GlobalTheory_T_exists_dividedPowers_dividedPowerPolyAlgebra_augIdeal
import Theorems.hex_e4.hex_1e.Thm_GlobalTheory_T_exists_dividedPowers_split_augmentation_extension
import Theorems.hex_3e.hex_1a.Thm_GlobalTheory_T_exists_lift_and_augmentation_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open GlobalTheory GlobalTheory.PDA
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (Q : PDPoly B),
    ∃ η : DividedPowers (Q.ext J), Q.IsStd δ η := by
  intro B _ J δ Q
  obtain ⟨η, hη⟩ := GlobalTheory.T.exists_dividedPowers_dividedPowerPolyAlgebra_augIdeal B Q
  obtain ⟨ε, hε⟩ := (GlobalTheory.T.exists_lift_and_augmentation_map B Q).2
  obtain ⟨θ, hθ, hθη⟩ := GlobalTheory.T.exists_dividedPowers_split_augmentation_extension B J δ Q.P ε Q.aug η hε
  refine ⟨θ, ⟨hθ, fun n ↦ ?_⟩⟩
  rw [hθη n _ (Q.e_succ_mem_aug 0), hη]
end PDPoly
end GlobalTheory.PDA
