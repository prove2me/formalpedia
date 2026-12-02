-- Prove2me | Definitions.hex_ef.hex_6c.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex
-- name    : GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T15:40:27.432441+00:00
-- url     : https://prove2.me/theorems/ef6c63b4-c5f1-508c-802e-fb17ba308b14
-- title:
--   Vanishing Index
-- statement:
--   Definitions and structural lemmas for Vanishing Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/VanishingIndex.lean

import Mathlib
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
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
attribute [local instance 2000] Rep.hV2
section FixedVector
variable {W : Type u} [Group W]
end FixedVector
section ZModTwo
variable {W : Type u} [Group W]
def zmodTwoAddHom {N : Type*} [AddCommGroup N] (m : N) (hm : 2 • m = 0) : ZMod 2 →+ N :=
  ZMod.lift 2 ⟨zmultiplesHom N m, by
    change ((2 : ℕ) : ℤ) • m = 0
    rw [natCast_zsmul]
    exact hm⟩
theorem zmodTwoAddHom_intCast {N : Type*} [AddCommGroup N] (m : N) (hm : 2 • m = 0) (k : ℤ) :
    zmodTwoAddHom m hm (k : ZMod 2) = k • m :=
  ZMod.lift_coe _ _ k
def zmodTwoHom (N : Rep.{u} (ULift.{u} ℤ) W) (m : N) (hm : 2 • m = 0) (hfix : ∀ w : W, N.ρ w m = m) :
    zmodRep.{u} W 2 ⟶ N :=
  Rep.ofHom ⟨(uliftIntLinearEquivAddHom (zmodRep.{u} W 2) N).symm
    ((zmodTwoAddHom m hm).comp (AddEquiv.ulift : ULift.{u} (ZMod 2) ≃+ ZMod 2).toAddMonoidHom),
    fun w => by
      refine LinearMap.ext fun a => ?_
      obtain ⟨a⟩ := a
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      change zmodTwoAddHom m hm (k : ZMod 2) = N.ρ w (zmodTwoAddHom m hm (k : ZMod 2))
      rw [zmodTwoAddHom_intCast, map_zsmul, hfix]⟩
end ZModTwo
instance isDiscreteRep_zmodRep {W : Type u} [Group W] [TopologicalSpace W] (n : ℕ) :
    IsDiscreteRep (zmodRep.{u} W n) :=
  isDiscreteRep_of_isTrivial (zmodRep.{u} W n)
section Tate
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
instance isDiscreteRep_coind_zmodRep_openSubgroup (W : OpenSubgroup G) (n : ℕ) :
    IsDiscreteRep (Rep.coind (W : Subgroup G).subtype (zmodRep.{u} (W : Subgroup G) n)) :=
  isDiscreteRep_coind W _
end Tate
end GroundTheory.ProfCoh


