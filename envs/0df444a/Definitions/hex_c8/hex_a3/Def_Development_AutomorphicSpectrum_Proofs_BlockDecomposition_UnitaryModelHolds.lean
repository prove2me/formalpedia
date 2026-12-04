-- Prove2me | Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:05.427471+00:00
-- url     : https://prove2.me/theorems/c8a326f5-2f32-59ae-9f45-ed801d7155ac
-- title:
--   Unitary Model Holds
-- statement:
--   Definitions and structural lemmas for Unitary Model Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory.Rg.BcB.F.Eig
namespace GlobalTheory.CompanionTheory.UMod
def op {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 P)
def kron {B : Type} [Fintype B] {n : B → Type} (M : ∀ w, Matrix (n w) (n w) ℂ) :
    Matrix (∀ w, n w) (∀ w, n w) ℂ :=
  Matrix.of fun a b => ∏ w, M w (a w) (b w)
section Kron
variable {B : Type} [Fintype B] [DecidableEq B] {n : B → Type} [∀ w, Fintype (n w)]
  [∀ w, DecidableEq (n w)]
end Kron
end GlobalTheory.CompanionTheory.UMod


