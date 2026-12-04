-- Prove2me | Definitions.hex_cc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameOrthogonalExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameOrthogonalExtension
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:46:18.940131+00:00
-- url     : https://prove2.me/theorems/cc31495c-fd87-5422-b433-dcbf73f977b6
-- title:
--   Hermitian Frame Orthogonal Extension
-- statement:
--   Definitions and structural lemmas for Hermitian Frame Orthogonal Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Formalism.BasicNotions.TH Matrix
namespace GlobalTheory.FrameAssemble
def col {n n₁ r₁ s₁ : ℕ} (ι : Matrix (Fin n) (Fin n₁) ℂ) (C₁ : Matrix (Fin n₁) (Ix r₁ s₁) ℂ) (e f : Fin n → ℂ) :
    Ix (r₁ + 1) (s₁ + 1) → Fin n → ℂ
  | .inl a => Fin.cases e (fun j => ι *ᵥ C₁ᵀ (.inl j)) a
  | .inr b => Fin.cases f (fun j => ι *ᵥ C₁ᵀ (.inr j)) b
def frame {n n₁ r₁ s₁ : ℕ} (ι : Matrix (Fin n) (Fin n₁) ℂ) (C₁ : Matrix (Fin n₁) (Ix r₁ s₁) ℂ) (e f : Fin n → ℂ) :
    Matrix (Fin n) (Ix (r₁ + 1) (s₁ + 1)) ℂ :=
  Matrix.of fun i a => col ι C₁ e f a i
end GlobalTheory.FrameAssemble


