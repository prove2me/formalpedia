-- Prove2me | Definitions.hex_4f.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatIrrConj
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatIrrConj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T09:36:31.696746+00:00
-- url     : https://prove2.me/theorems/4fe0efda-358f-5ba8-9b1f-cf6643f02f8b
-- title:
--   Mat Irr Conj
-- statement:
--   Definitions and structural lemmas for Mat Irr Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MatIrrConj.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Ua5.MatIrr.{u_1, u_2} :
    {G : Type u_1} →
      [inst : Group G] → {R : Type u_2} → [CommRing R] → {m : ℕ} → Subgroup G → (G → Matrix (Fin m) (Fin m) R) → Prop :=
    fun {G : Type u_1} [Group G] {R : Type u_2} [CommRing R] {m : ℕ} (H : Subgroup G) (a : G → Matrix (Fin m) (Fin m) R) ↦
      ∀ (W : Submodule R (Fin m → R)), (∀ g ∈ H, ∀ v ∈ W, (a g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤


