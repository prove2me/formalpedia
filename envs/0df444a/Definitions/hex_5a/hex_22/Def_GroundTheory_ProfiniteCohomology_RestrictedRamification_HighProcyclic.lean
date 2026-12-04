-- Prove2me | Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:48:40.056982+00:00
-- url     : https://prove2.me/theorems/5a22fa83-0bea-5824-ad2c-c4960eb61841
-- title:
--   High Procyclic
-- statement:
--   Definitions and structural lemmas for High Procyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
structure IsPrimePowGenerator {G : Type*} [Group G] [TopologicalSpace G] (ℓ : ℕ) (σ : G) : Prop where

  dense : IsTopologicalGenerator σ

  exists_hom : ∀ b : ℕ, ∃ φ : G →* Multiplicative (ZMod (ℓ ^ b)),
    IsOpen (φ.ker : Set G) ∧ φ σ = Multiplicative.ofAdd 1
section Quotient
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]
end Quotient
section Cocycle
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Rep.{u} k G} {σ : G} [IsDiscreteRep A]
end Cocycle
section Primary
end Primary
section CocyclePrimary
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {ℓ : ℕ} {σ : G}
end CocyclePrimary
end GroundTheory.ProfCoh


