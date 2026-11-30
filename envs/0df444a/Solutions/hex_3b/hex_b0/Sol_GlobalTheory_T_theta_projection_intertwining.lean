-- Prove2me | solution 1 for GlobalTheory.T.theta_projection_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:55.083618+00:00
-- url     : https://prove2.me/submissions/232be2cb-4359-479c-9b08-6d5ed6d270bd

import Mathlib
import Definitions.hex_ca.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwining
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Theorems.hex_25.hex_c3.Thm_GlobalTheory_DetInv_proj_redC_intertwine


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (C : Type) [Field C] [Algebra O C] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (f : RL p O Λ →+* O) (e e' : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)) (π π' : (Fin h → C) →ₗ[C] (Fin N → C)) (X : Matrix (Fin h) (Fin h) (Ainf p O)) (Y : Matrix (Fin N) (Fin N) (RL p O Λ)), IsProj C e f π → IsProj C e' f π' → IsMat e e' X Y → ∀ z, π' (redC C X z) = Y.map ((algebraMap O C).comp f) *ᵥ π z := by
  first | exact @GlobalTheory.DetInv.proj_redC_intertwine | exact GlobalTheory.DetInv.proj_redC_intertwine | (intros; apply GlobalTheory.DetInv.proj_redC_intertwine <;> assumption)
end _root_.GlobalTheory.T
