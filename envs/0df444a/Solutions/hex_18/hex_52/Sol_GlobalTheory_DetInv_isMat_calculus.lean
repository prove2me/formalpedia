-- Prove2me | solution 1 for GlobalTheory.DetInv.isMat_calculus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:20.383483+00:00
-- url     : https://prove2.me/submissions/536eed79-2e7a-4e2c-9273-c488dad118b8

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_75.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMatrixCompositionUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (e e' e'' : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)), (∀ X X' Y Y', IsMat e e' X Y → IsMat e' e'' X' Y' → IsMat e e'' (X' * X) (Y' * Y)) ∧ (∀ X Y Y', IsMat e e' X Y → IsMat e e' X Y' → Y = Y') ∧ ∀ c : Ainf p O, IsMat e e (c • (1 : Matrix (Fin h) (Fin h) (Ainf p O))) ((inA c : RL p O Λ) • (1 : Matrix (Fin N) (Fin N) (RL p O Λ))) := by
  intro p _ O _ _ _ Λ _ _ N h e e' e''
  refine ⟨?_, ?_, ?_⟩
  · intro X X' Y Y' h1 h2 w
    rw [← Matrix.mulVec_mulVec, h1 w, h2 (Y *ᵥ w), Matrix.mulVec_mulVec]
  · intro X Y Y' h1 h2
    have key : ∀ w, Y *ᵥ w = Y' *ᵥ w := fun w => e'.injective ((h1 w).symm.trans (h2 w))
    ext i j
    have := congrFun (key (Pi.single j 1)) i
    simpa using this
  · intro c w
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← map_smul, algebraMap_smul]
end GlobalTheory.DetInv
