-- Prove2me | Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:32:44.898625+00:00
-- url     : https://prove2.me/theorems/bc2b5662-65f8-5397-9fe1-f584b5f30130
-- title:
--   Wirt Const
-- statement:
--   Definitions and structural lemmas for Wirt Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WirtConst.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MatDeriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
def dMat (H : E → Matrix (Fin m) (Fin m) ℂ) (w ξ : E) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => fderiv ℝ (fun w' => H w' a b) w ξ
def wirt (H : E → Matrix (Fin m) (Fin m) ℂ) (w ξ : E) : Matrix (Fin m) (Fin m) ℂ :=
  (1 / 2 : ℂ) • (dMat H w ξ - Complex.I • dMat H w (Complex.I • ξ))
end GlobalTheory.MatDeriv


