-- Prove2me | Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:37:44.667554+00:00
-- url     : https://prove2.me/theorems/94921205-1998-5f0c-962e-ddb96d62d880
-- title:
--   Hyperbolic Frame Congruent Split Herm Gram
-- statement:
--   Definitions and structural lemmas for Hyperbolic Frame Congruent Split Herm Gram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
namespace UpperTheory.Lit.Bur.BesselFrame
def frameMat {m r : ℕ} (e f : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ)
    (Fa : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ) (y : Fin (2 * r + m + 1) → ℂ) :
    Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ := fun i j =>
  if h : j.val < r then e i ⟨j.val, h⟩
  else if h2 : j.val < r + m then Fa i ⟨j.val - r, by omega⟩
  else if h3 : j.val = r + m then y i
  else f i ⟨2 * r + m - j.val, by have := j.isLt; omega⟩
section
variable {m r : ℕ} (e f : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ)
    (Fa : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ) (y : Fin (2 * r + m + 1) → ℂ)
end
section Hpk
variable {m r : ℕ}
open Formalism.QuantumDeterminants
end Hpk
section Form
variable {n : Type} [Fintype n]
def bf (J : Matrix n n ℂ) (u v : n → ℂ) : ℂ := star u ⬝ᵥ (J *ᵥ v)
end Form
end UpperTheory.Lit.Bur.BesselFrame
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec


