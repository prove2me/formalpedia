-- Prove2me | solution 1 for GlobalTheory.T.frame_transition_psi_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:33:01.638894+00:00
-- url     : https://prove2.me/submissions/38aa8315-bcac-49d8-994f-c2674cfb41c5

import Mathlib
import Definitions.hex_49.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameTransitionPsiMatrix
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_4f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameTransitionPsiMatrixStatement
import Theorems.hex_1d.hex_71.Thm_GlobalTheory_DetInv_isMat_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (ψ : RL p O Λ →+* RL p O Λ) (e e' t t' : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)) (X : Matrix (Fin h) (Fin h) (Ainf p O)) (Y : Matrix (Fin N) (Fin N) (RL p O Λ)), Function.Surjective ψ → (∀ w, t (fun i => ψ (w i)) = fun j => phiInv p O (e w j)) → (∀ w, t' (fun i => ψ (w i)) = fun j => phiInv p O (e' w j)) → IsMat e e' X Y → IsMat t t' (X.map (phiInv p O)) (Y.map ψ) := by
  first | exact @GlobalTheory.DetInv.isMat_twist | exact GlobalTheory.DetInv.isMat_twist | (intros; apply GlobalTheory.DetInv.isMat_twist <;> assumption)
end _root_.GlobalTheory.T
