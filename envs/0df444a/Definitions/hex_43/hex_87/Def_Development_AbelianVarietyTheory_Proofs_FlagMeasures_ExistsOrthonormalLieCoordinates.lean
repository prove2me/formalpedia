-- Prove2me | Definitions.hex_43.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLieCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLieCoordinates
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:30:03.966867+00:00
-- url     : https://prove2.me/theorems/4387bac0-3c88-560d-8518-4263da56405e
-- title:
--   Exists Orthonormal Lie Coordinates
-- statement:
--   Definitions and structural lemmas for Exists Orthonormal Lie Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalLieCoordinates.lean

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
namespace GlobalTheory.NilCovSec
open GlobalTheory.NilCov
variable {n : ℕ}
def jInv (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := Jm ε * Xᴴ * Jm ε
variable (ε : Fin n → Bool)
def iter (Y : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Nat.rec Y (fun _ X => Y - (1 / 2 : ℝ) • (jInv ε X * X)) k
variable {ε} {A : ℕ → Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
end GlobalTheory.NilCovSec


