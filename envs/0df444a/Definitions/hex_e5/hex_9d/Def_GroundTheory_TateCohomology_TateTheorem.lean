-- Prove2me | Definitions.hex_e5.hex_9d.Def_GroundTheory_TateCohomology_TateTheorem
-- name    : GroundTheory_TateCohomology_TateTheorem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T07:08:27.41438+00:00
-- url     : https://prove2.me/theorems/e59db344-0a5c-539a-aec4-ddbff8c65d66
-- title:
--   Tate Theorem
-- statement:
--   Definitions and structural lemmas for Tate Theorem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateTheorem.lean

import Mathlib
import Definitions.hex_d2.hex_36.Def_GroundTheory_TateCohomology_SplittingCohTrivial
import Definitions.hex_00.hex_20.Def_GroundTheory_TateCohomology_TateDeltaZero
import Definitions.hex_cc.hex_a6.Def_GroundTheory_TateCohomology_TateSubgroupMaps
import Theorems.hex_ea.hex_2d.Thm_GroundTheory_GroupCoh_CohTrivial_tateAcyclic
import Theorems.hex_9e.hex_54.Thm_GroundTheory_GroupCoh_cohTrivial_splittingModule
import Theorems.hex_5b.hex_7e.Thm_GroundTheory_GroupCoh_tateAcyclic_leftRegular
import Theorems.hex_37.hex_cd.Thm_GroundTheory_GroupCoh_tateAcyclic_res_leftRegular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory Limits Rep
namespace GroundTheory.GroupCoh
section Basics
variable {G : Type} [Group G] [Fintype G] (S : Subgroup G) [Fintype S]
omit [Fintype G] in

noncomputable def tateOneClass : tateCohomology (Rep.trivial ℤ S ℤ) 0 :=
  ((tateCohomologyZeroIso ℤ S).app (Rep.trivial ℤ S ℤ)).inv.hom
    (Submodule.Quotient.mk ⟨(1 : ℤ), fun _ => rfl⟩)
end Basics
section Tate
variable {G : Type} [Group G] [Fintype G] (M : Rep ℤ G) (u : groupCohomology M 2)
  (h1 : ∀ S : Subgroup G, IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup G,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup G) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
include h1 h2 h3
noncomputable def tateTheoremIsoTop (n : ℤ) :
    tateCohomology (Rep.trivial ℤ G ℤ) n ≅ tateCohomology M (n + 2) :=
  @asIso _ _ _ _ (TateCohomology.δ (augTrivSES_shortExact ℤ G) n)
      (isIso_δ_of_tateAcyclic (augTrivSES_shortExact ℤ G) (tateAcyclic_leftRegular (k := ℤ)) n) ≪≫
    @asIso _ _ _ _ (TateCohomology.δ (splittingSES_shortExact M u) (n + 1))
      (isIso_δ_of_tateAcyclic (splittingSES_shortExact M u)
        (cohTrivial_splittingModule M u h1 h2 h3).tateAcyclic (n + 1)) ≪≫
    eqToIso (congrArg (tateCohomology M) (by ring))
variable (S : Subgroup G) [Fintype S]
noncomputable def tateTheoremIso (n : ℤ) :
    tateCohomology (Rep.trivial ℤ S ℤ) n ≅ tateCohomology (res S.subtype M) (n + 2) :=
  @asIso _ _ _ _ (TateCohomology.δ (augTrivSES_res_shortExact ℤ S.subtype) n)
      (isIso_δ_of_tateAcyclic (augTrivSES_res_shortExact ℤ S.subtype)
        (tateAcyclic_res_leftRegular S) n) ≪≫
    @asIso _ _ _ _ (TateCohomology.δ ((shortExact_res S.subtype).2 (splittingSES_shortExact M u)) (n + 1))
      (isIso_δ_of_tateAcyclic ((shortExact_res S.subtype).2 (splittingSES_shortExact M u))
        (cohTrivial_splittingModule M u h1 h2 h3 S) (n + 1)) ≪≫
    eqToIso (congrArg (tateCohomology (res S.subtype M)) (by ring))
noncomputable def tateReciprocityIso :
    tateCohomology (Rep.trivial ℤ S ℤ) (-2) ≅ tateCohomology (res S.subtype M) 0 :=
  tateTheoremIso M u h1 h2 h3 S (-2) ≪≫ eqToIso (congrArg (tateCohomology (res S.subtype M)) (by norm_num))
end Tate
end GroundTheory.GroupCoh


