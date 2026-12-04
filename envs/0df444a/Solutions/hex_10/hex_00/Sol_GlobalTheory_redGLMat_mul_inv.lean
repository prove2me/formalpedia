-- Prove2me | solution 1 for GlobalTheory.redGLMat_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:04:29.773104+00:00
-- url     : https://prove2.me/submissions/588b7693-3feb-4d49-86a6-f29de2d17321

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
import Theorems.hex_72.hex_e5.Thm_GlobalTheory_redGL_single_mem
import Theorems.hex_e1.hex_e3.Thm_GlobalTheory_redGL_redV_single
import Theorems.hex_03.hex_82.Thm_GlobalTheory_redGLMat_mulVec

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
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ}
namespace GlobalTheory
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (κ κ' : Sp E n ≃ₗ[E] Sp E n)
    (hκ : κ ∈ GLint E n P) (hκ' : κ' ∈ GLint E n P) (h : ∀ x, κ (κ' x) = x) :
    redGLMat P κ * redGLMat P κ' = 1 := by
  ext i j
  have h1 := redGLMat_mulVec P κ hκ (κ' (Pi.single j 1)) ((hκ' _).2 (redGL_single_mem P j))
  rw [h, redGL_redV_single] at h1
  have h2 := congrFun h1 i
  rw [Matrix.one_apply, ← Pi.single_apply j (1 : 𝓞 E ⧸ P.asIdeal) i, h2]
  rfl
end GlobalTheory
