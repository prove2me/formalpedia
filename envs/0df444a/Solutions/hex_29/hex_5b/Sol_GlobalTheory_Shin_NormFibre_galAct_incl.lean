-- Prove2me | solution 1 for GlobalTheory.Shin.NormFibre.galAct_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:53.925404+00:00
-- url     : https://prove2.me/submissions/b91b9f52-e3a0-4dcf-93f6-03a4c492d291

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicPropertiesStatement
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTwistedNormOneMulCardFixedUnitsStatement
import Definitions.hex_8d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMapSurjectiveFiniteField
import Definitions.hex_56.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIsGaloisTwistedNormGLMulCardGL
import Theorems.hex_af.hex_47.Thm_GlobalTheory_Shin_galAct_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.NormFibre
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
namespace GlobalTheory.Shin.NormFibre
theorem _root_.solution (n : ℕ) (t : F' ≃ₐ[F] F') (γ : GL (Fin n) F) :
    galAct F F' n t (incl F F' n γ) = incl F F' n γ := by
  ext i j
  simp [galAct_apply, gal, incl]
end GlobalTheory.Shin.NormFibre
