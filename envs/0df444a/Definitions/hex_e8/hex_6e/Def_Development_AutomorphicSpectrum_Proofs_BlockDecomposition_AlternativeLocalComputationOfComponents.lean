-- Prove2me | Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:43:17.888394+00:00
-- url     : https://prove2.me/theorems/e86e0010-2c1f-512c-8550-f1ae98eec0b5
-- title:
--   Alternative Local Computation Of Components
-- statement:
--   Definitions and structural lemmas for Alternative Local Computation Of Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
namespace GlobalTheory.CompanionTheory.Jp
namespace AltPf
variable {n : ℕ}
section Blocks
variable {R : Type} [CommRing R]
end Blocks
section Height
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
end Height
section Residue
variable {k : Type} [Field k] [Fintype k]
def Wz (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (z : ℂ) (g : GL (Ix n) k) : ℂ :=
  ∑ Y : Matrix (Fin n) (Fin n) k, coY ψ₀ β Y *
    (Fintype.card k : ℂ) ^ (((iD (g * nU Y) : ℂ) - iD g) * (2 * z + n))
def cZ (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (z : ℂ) : ℂ :=
  sumG (fun g => (Fintype.card k : ℂ) ^ (2 * n * iD g) * Wz ψ₀ β z g) /
    sumG (fun g : GL (Ix n) k => (Fintype.card k : ℂ) ^ (2 * n * iD g))
end Residue
end AltPf
end GlobalTheory.CompanionTheory.Jp
end


