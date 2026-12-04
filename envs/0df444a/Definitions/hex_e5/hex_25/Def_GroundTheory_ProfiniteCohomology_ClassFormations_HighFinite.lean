-- Prove2me | Definitions.hex_e5.hex_25.Def_GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite
-- name    : GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T20:59:05.43491+00:00
-- url     : https://prove2.me/theorems/e525e383-7792-5952-a503-627dadab6d2b
-- title:
--   High Finite
-- statement:
--   Definitions and structural lemmas for High Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/HighFinite.lean

import Mathlib
import Definitions.hex_d9.hex_0b.Def_GroundTheory_TateCohomology_TateCup
import Definitions.hex_66.hex_3e.Def_GroundTheory_TateCohomology_CupTateShift
import Definitions.hex_26.hex_07.Def_GroundTheory_TateCohomology_CupTateNatural
import Definitions.hex_7e.hex_4e.Def_GroundTheory_TateCohomology_CupFunctorial
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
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
namespace GroundTheory.GroupCoh
open CategoryTheory MonoidalCategory groupCohomology Rep
section Top
variable {k : Type} [CommRing k] {Γ : Type} [Group Γ]
abbrev topHom (Γ : Type) [Group Γ] : Γ →* (⊤ : Subgroup Γ) :=
  (Subgroup.topEquiv (G := Γ)).symm.toMonoidHom
def topBackHom (A : Rep k Γ) : res (topHom Γ) (res (⊤ : Subgroup Γ).subtype A) ⟶ A :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
def topBackTrivialHom : res (topHom Γ) (Rep.trivial k (⊤ : Subgroup Γ) k) ⟶ Rep.trivial k Γ k :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
end Top
section Tate
variable {Γ : Type} [Group Γ] [Fintype Γ] (M : Rep ℤ Γ) (u : groupCohomology M 2)
  (h1 : ∀ S : Subgroup Γ, Limits.IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup Γ,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup Γ) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
include h1 h2 h3
end Tate
end GroundTheory.GroupCoh


