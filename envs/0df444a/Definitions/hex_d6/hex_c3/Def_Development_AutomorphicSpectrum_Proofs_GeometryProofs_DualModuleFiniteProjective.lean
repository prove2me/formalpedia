-- Prove2me | Definitions.hex_d6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjective
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:52:01.386447+00:00
-- url     : https://prove2.me/theorems/d6c31ca4-92a7-4d80-a16f-b508f3309fbd
-- title:
--   Dual Module Finite Projective
-- statement:
--   Definitions and structural lemmas for Dual Module Finite Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualModuleFiniteProjective.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ggeo.HomDual
noncomputable def homEquivDual (R P : Type) [CommRing R] (f : R) [AddCommGroup P] [Module R P]
    [Module (Localization.Away f) P] [IsScalarTower R (Localization.Away f) P] :
    (P →ₗ[R] Localization.Away f) ≃ₗ[Localization.Away f] Module.Dual (Localization.Away f) P :=
  { toFun := fun g =>
      LinearMap.extendScalarsOfIsLocalization (Submonoid.powers f) (Localization.Away f) g
    invFun := fun g => g.restrictScalars R
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
end GlobalTheory.CompanionTheory.Ggeo.HomDual


