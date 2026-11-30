-- Prove2me | Definitions.hex_2d.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_CocycleZeroMemInvariants
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_CocycleZeroMemInvariants
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:01:16.451796+00:00
-- url     : https://prove2.me/theorems/2da0fce5-36e6-4e2b-ad0d-dc91e93c856e
-- title:
--   Cocycle Zero Mem Invariants
-- statement:
--   Definitions and structural lemmas for Cocycle Zero Mem Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/CocycleZeroMemInvariants.lean

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Theorems.hex_f3.hex_4d.Thm_ReciprocityTheory_Gal_coboundaries_le_cocycles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal UpperTheory.V.Base
section
variable {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DiscreteTopology M]
noncomputable def cob (ρ : Representation R G M) (hρ : ContAction ρ) (U : Subgroup G) (m : M) : Z1U ρ U :=
  ⟨d0 (ρ.comp U.subtype : Representation R U M) m, coboundaries_le_cocycles (ρ.comp U.subtype : Representation R U M)
    (Continuous.comp (f := fun p : U × M => ((p.1.1, p.2) : G × M)) hρ (by fun_prop)) ⟨m, rfl⟩⟩
def Z0 (ρ : Representation R G M) (U' U : Subgroup G) : Submodule R (Z1U ρ U) where
  carrier := {z | ∀ u : U, u.1 ∈ U' → z.1 u = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb u hu => by
    show a.1 u + b.1 u = 0
    rw [ha u hu, hb u hu, add_zero]
  smul_mem' := fun c a ha u hu => by
    show c • a.1 u = 0
    rw [ha u hu, smul_zero]
end


