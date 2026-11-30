-- Prove2me | Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
-- name    : Formalism_PeriodIntegrals_SSAscent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T17:08:37.483832+00:00
-- url     : https://prove2.me/theorems/8c80563f-ac2b-4290-930d-5efd409a5dca
-- title:
--   SSAscent
-- statement:
--   Definitions and structural lemmas for SSAscent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/SSAscent.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI
namespace SSAscent
section Rep
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}
def IsInv (ρ : Γ →* GL (Fin a) k) (W : Submodule k (Fin a → k)) : Prop :=
  ∀ g, ∀ v ∈ W, (ρ g : Matrix (Fin a) (Fin a) k).mulVec v ∈ W
def IsSSRep (ρ : Γ →* GL (Fin a) k) : Prop :=
  ∀ W, IsInv ρ W → ∃ W', IsInv ρ W' ∧ IsCompl W W'
end Rep
def mapRep {Γ : Type} [Group Γ] {A B : Type} [CommRing A] [CommRing B] {a : ℕ} (f : A →+* B)
    (ρ : Γ →* GL (Fin a) A) : Γ →* GL (Fin a) B :=
  (Units.map (f.mapMatrix : Matrix (Fin a) (Fin a) A →+* Matrix (Fin a) (Fin a) B).toMonoidHom).comp ρ
end SSAscent
open SSAscent
def SSAscent : Prop :=
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (Γ : Type) [Group Γ] (a : ℕ)
    (ρ : Γ →* GL (Fin a) K), IsSSRep ρ → IsSSRep (mapRep (algebraMap K L) ρ)
end PI


