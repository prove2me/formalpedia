-- Prove2me | solution 1 for GlobalTheory.T.p_adic_embeddings_same_norm_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:42:50.274133+00:00
-- url     : https://prove2.me/submissions/ffa122ca-7a68-4feb-bfbb-3c0b33833fc7

import Mathlib
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugate
import Mathlib
import Definitions.hex_48.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugateStatement
import Theorems.hex_01.hex_b4.Thm_GlobalTheory_CpAlgEmb_exists_isometric_ringEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (ι ι' : AlgebraicClosure F →+* ℂ_[p]), (∀ a, ‖ι a‖ = ‖ι' a‖) → ∃ σ : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ a, σ (ι' a) = ι a := by
  first | exact @GlobalTheory.CpAlgEmb.exists_isometric_ringEquiv | exact GlobalTheory.CpAlgEmb.exists_isometric_ringEquiv | (intros; apply GlobalTheory.CpAlgEmb.exists_isometric_ringEquiv <;> assumption)
end _root_.GlobalTheory.T
