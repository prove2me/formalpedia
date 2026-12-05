-- Prove2me | Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T23:08:55.348714+00:00
-- url     : https://prove2.me/theorems/dc4bd5a8-4699-5828-a622-ad2668a18fd5
-- title:
--   Right Derivative Nil Radical Invariant
-- statement:
--   Definitions and structural lemmas for Right Derivative Nil Radical Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightDerivativeNilRadicalInvariant.lean

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_d6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
namespace GlobalTheory.TorFinKill
variable {n : ℕ} {G : Type} [Group G]
end GlobalTheory.TorFinKill
namespace GlobalTheory.TorFinKill
variable {n : ℕ} {G : Type} [Group G]
def IsLeftInv {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G} (N : Subgroup G) (f : smLoc J s) : Prop :=
  ∀ ν ∈ N, ∀ g, f.1 (ν * g) = f.1 g
end GlobalTheory.TorFinKill
namespace GlobalTheory.TorFin
end GlobalTheory.TorFin


