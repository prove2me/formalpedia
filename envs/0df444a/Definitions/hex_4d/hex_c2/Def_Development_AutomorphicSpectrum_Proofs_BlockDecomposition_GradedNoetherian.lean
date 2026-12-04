-- Prove2me | Definitions.hex_4d.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedNoetherian
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedNoetherian
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:36:37.788775+00:00
-- url     : https://prove2.me/theorems/4dc2d4df-c5ac-512b-8ffa-3939d1303956
-- title:
--   Graded Noetherian
-- statement:
--   Definitions and structural lemmas for Graded Noetherian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedNoetherian.lean

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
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
open DirectSum
namespace GlobalTheory.CompanionTheory.GE.GNoeth
variable {R : Type} [CommRing R] {M : ℕ → Type} [∀ e, AddCommGroup (M e)] [∀ e, Module R (M e)]
def shiftOp (T : ∀ e, M e →ₗ[R] M (e + 1)) : Module.End R (⨁ e, M e) :=
  DirectSum.toModule R ℕ _ (fun e => DirectSum.lof R ℕ M (e + 1) ∘ₗ T e)
end GlobalTheory.CompanionTheory.GE.GNoeth


