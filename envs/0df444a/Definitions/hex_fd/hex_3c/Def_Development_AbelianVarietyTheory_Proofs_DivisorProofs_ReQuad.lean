-- Prove2me | Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:54:11.779752+00:00
-- url     : https://prove2.me/theorems/fd3c9b13-2822-55c9-98ef-d57b39e16f51
-- title:
--   Re Quad
-- statement:
--   Definitions and structural lemmas for Re Quad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReQuad.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real
noncomputable section
namespace GlobalTheory.ThetaMet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
def quad (τ : E → Matrix (Fin g) (Fin g) ℂ) (P : Pt E g) : ℝ :=
  (fun i => (P.2 i).im) ⬝ᵥ ((((τ P.1).map Complex.im)⁻¹) *ᵥ fun i => (P.2 i).im)
def reQuad (τ : E → Matrix (Fin g) (Fin g) ℂ) (P : Pt E g) : ℝ :=
  (fun i => flat τ P (Sum.inl i)) ⬝ᵥ (((τ P.1).map Complex.re) *ᵥ fun i => flat τ P (Sum.inl i))
end GlobalTheory.ThetaMet


