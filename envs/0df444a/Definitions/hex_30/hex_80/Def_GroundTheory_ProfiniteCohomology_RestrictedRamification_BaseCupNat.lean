-- Prove2me | Definitions.hex_30.hex_80.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupNat
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupNat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:17:55.200596+00:00
-- url     : https://prove2.me/theorems/3080c85a-1b15-5a71-b874-56d5206737ba
-- title:
--   Base Cup Nat
-- statement:
--   Definitions and structural lemmas for Base Cup Nat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupNat.lean

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
section CompactCupNatural
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A A' B C C' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B] [IsDiscreteRep C]
  [IsDiscreteRep C'] {Aᵥ A'ᵥ Cᵥ C'ᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)]
  [∀ v, IsDiscreteRep (A'ᵥ v)] [∀ v, IsDiscreteRep (Cᵥ v)] [∀ v, IsDiscreteRep (C'ᵥ v)]
  {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v} {a' : ∀ v, Rep.res (φ v).toMonoidHom A' ⟶ A'ᵥ v}
  {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v} {c' : ∀ v, Rep.res (φ v).toMonoidHom C' ⟶ C'ᵥ v}
end CompactCupNatural
end GroundTheory.ProfCoh


