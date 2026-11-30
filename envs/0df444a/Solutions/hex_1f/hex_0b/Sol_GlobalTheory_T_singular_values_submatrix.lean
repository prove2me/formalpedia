-- Prove2me | solution 1 for GlobalTheory.T.singular_values_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:44:36.778064+00:00
-- url     : https://prove2.me/submissions/01472e33-e852-4fff-9095-4a7825086f7f

import Mathlib
import Definitions.hex_11.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrix
import Mathlib
import Definitions.hex_a5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrixStatement
import Theorems.hex_7d.hex_fa.Thm_GlobalTheory_singularValues_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ι ≃ Fin p) (β : κ ≃ Fin q) (B : Matrix (Fin p) (Fin q) ℂ), (Matrix.toEuclideanLin (B.submatrix α β) : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι).singularValues = (Matrix.toEuclideanLin B : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin p)).singularValues := by
  first | exact @GlobalTheory.singularValues_submatrix | exact GlobalTheory.singularValues_submatrix | (intros; apply GlobalTheory.singularValues_submatrix <;> assumption)
end _root_.GlobalTheory.T
