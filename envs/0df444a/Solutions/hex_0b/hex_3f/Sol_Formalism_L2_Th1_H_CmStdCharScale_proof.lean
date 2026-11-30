-- Prove2me | solution 1 for Formalism.L2.Th1.H.CmStdCharScale_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:01:26.323801+00:00
-- url     : https://prove2.me/submissions/3a4f7f6d-a6e0-4f6b-993f-2fbdb77d9d88

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_5c.hex_0f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_ScalePairMulMulEq
import Theorems.hex_a4.hex_89.Thm_Formalism_L2_Th1_H_smul_mem_stdLat_scale
import Theorems.hex_a8.hex_80.Thm_Formalism_L2_Th1_H_alphaQ_scale
import Theorems.hex_22.hex_43.Thm_Formalism_L2_Th1_H_stdChar_scale
import Theorems.hex_ee.hex_3b.Thm_Formalism_L2_Th1_H_CmStdChar_proof


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.F (scalePair)
namespace Formalism.L2.Th1.H
theorem _root_.solution : CmStdCharScale := by
  intro a b c d ha hd lam hlam h4 hodd h8 n _ _ x hx
  obtain ⟨y, rfl⟩ : ∃ y : n → ℂ, x = lam • y := ⟨lam⁻¹ • x, by rw [smul_inv_smul₀ hlam]⟩
  unfold cmL at hx ⊢
  rw [smul_mem_stdLat_scale] at hx
  rw [alphaQ_scale, stdChar_scale]
  exact CmStdChar_proof a b c d ha hd h4 hodd h8 n y hx
end Formalism.L2.Th1.H
