-- Prove2me | Definitions.hex_60.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PNilEmb
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PNilEmb
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:25:33.913337+00:00
-- url     : https://prove2.me/theorems/60aa8abb-4eb8-491b-bc8a-7dbf6a68b63b
-- title:
--   PNil Emb
-- statement:
--   Definitions and structural lemmas for PNil Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PNilEmb.lean

import Mathlib
import Definitions.hex_e0.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_DinvExact
import Definitions.hex_28.hex_32.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Module
namespace UpperTheory.Gal.crystallineComparison
section Comm
variable {L M N : Type} [Field L] [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
end Comm
section
variable {F G B : Type} [Field F] [Group G] [AddCommGroup B] [Module F B] (σ : G → End F B) (ψ : End F B)
  {L : Type} [Field L] [Algebra F L] {V W : Type} [AddCommGroup V] [Module L V] [Module F V] [IsScalarTower F L V]
  [AddCommGroup W] [Module L W] [Module F W] [IsScalarTower F L W]
def ext1 (B : Type) [AddCommGroup B] [Module F B] (f : V →ₗ[L] W) : V ⊗[F] B →ₗ[L] W ⊗[F] B :=
  AlgebraTensorModule.map f (LinearMap.id : B →ₗ[F] B)
end
end UpperTheory.Gal.crystallineComparison


