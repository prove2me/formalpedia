-- Prove2me | solution 1 for GlobalTheory.exists_GL_redV_of_mem_GLint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:34:57.716776+00:00
-- url     : https://prove2.me/submissions/f3ceef07-c685-445e-9426-e2c6ccbd887a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
import Theorems.hex_03.hex_82.Thm_GlobalTheory_redGLMat_mulVec
import Theorems.hex_10.hex_00.Thm_GlobalTheory_redGLMat_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ)
    (P : HeightOneSpectrum (𝓞 E)) (κ : Sp E n ≃ₗ[E] Sp E n) (hκ : κ ∈ GLint E n P) :
    ∃ h : GL (Fin n) (𝓞 E ⧸ P.asIdeal), ∀ x ∈ stdAt E n P, redV P (κ x) = h.1.mulVec (redV P x) := by
  have hκ' : κ⁻¹ ∈ GLint E n P := inv_mem hκ
  exact ⟨⟨redGLMat P κ, redGLMat P κ⁻¹,
    redGLMat_mul_inv P κ κ⁻¹ hκ hκ' fun x => LinearEquiv.apply_symm_apply κ x,
    redGLMat_mul_inv P κ⁻¹ κ hκ' hκ fun x => LinearEquiv.symm_apply_apply κ x⟩,
    fun x hx => redGLMat_mulVec P κ hκ x hx⟩
end GlobalTheory
