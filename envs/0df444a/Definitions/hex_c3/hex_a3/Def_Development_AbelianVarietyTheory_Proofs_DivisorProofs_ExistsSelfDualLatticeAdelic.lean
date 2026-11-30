-- Prove2me | Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:47:31.298075+00:00
-- url     : https://prove2.me/theorems/c3a35106-d4ca-41ed-890e-433a945f3a7d
-- title:
--   Exists Self Dual Lattice Adelic
-- statement:
--   Definitions and structural lemmas for Exists Self Dual Lattice Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeAdelic.lean

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
namespace GlobalTheory.MaxEvenLat
open Formalism.UG
variable {A : Type} [CommRing A] {n : ℕ}
end GlobalTheory.MaxEvenLat
namespace GlobalTheory.MaxEvenLat
open Formalism.UG
def IsEven {A : Type} [CommRing A] {n : ℕ} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A)
    (R : Subring A) (L : Submodule R (Fin n → A)) : Prop :=
  (∀ u ∈ L, ∀ v ∈ L, hform σ J u v ∈ R) ∧ (∀ u ∈ L, ∃ b ∈ R, hform σ J u u = b + σ b)
end GlobalTheory.MaxEvenLat


