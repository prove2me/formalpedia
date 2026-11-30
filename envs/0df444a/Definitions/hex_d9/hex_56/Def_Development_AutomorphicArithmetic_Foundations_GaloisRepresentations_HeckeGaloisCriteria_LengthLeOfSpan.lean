-- Prove2me | Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:23:53.801492+00:00
-- url     : https://prove2.me/theorems/d95612e1-af3f-494f-9aff-98e8464d739a
-- title:
--   Length Le Of Span
-- statement:
--   Definitions and structural lemmas for Length Le Of Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
  [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
abbrev inL (O M : Type) [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M] : Submodule O (FractionRing O ⊗[O] M) :=
  LinearMap.range (TensorProduct.mk O (FractionRing O) M 1)
abbrev upL (Y : Set X) : Submodule O (FractionRing O ⊗[O] M) :=
  (⨆ x ∈ Y, heckeEig T act x).restrictScalars O ⊓ (inL O M ⊔ (⨆ x ∈ Yᶜ, heckeEig T act x).restrictScalars O)
abbrev lowL (Y : Set X) : Submodule O (FractionRing O ⊗[O] M) := inL O M ⊓ (⨆ x ∈ Y, heckeEig T act x).restrictScalars O
end UpperTheory.GalC.Alg


