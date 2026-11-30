-- Prove2me | Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T07:46:15.738815+00:00
-- url     : https://prove2.me/theorems/3728dd80-6a97-5077-90d5-017d3107d896
-- title:
--   Higher Direct Images Vanish Of Is Affine Hom
-- statement:
--   Definitions and structural lemmas for Higher Direct Images Vanish Of Is Affine Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean

import Mathlib
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfAcyclic
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Theorems.hex_81.hex_b0.Thm_GlobalTheory_SheafPull_higherDirectImagesVanish_of_basis
import Theorems.hex_be.hex_ba.Thm_GlobalTheory_SheafPull_map_sitePull
import Theorems.hex_75.hex_72.Thm_GlobalTheory_SheafPull_sitePull_map
import Theorems.hex_78.hex_1e.Thm_P2M_GlobalTheory_cohOn_toH__smul_89e6e45ccfe4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
namespace GlobalTheory
section Space
open SheafPull SheafLES
attribute [-instance] hasSheafify_topCat hasExt_sheaf_topCat
variable {X Y : TopCat.{u}} [HasExt.{u} (AbSheaf X)] [HasExt.{u} (AbSheaf Y)] (f : Y ⟶ X)
  {F F' : AbSheaf X} {G G' : AbSheaf Y} (φ : F ⟶ (push f).obj G) (n : ℕ)
  {V V' : Opens X} {W W' : Opens Y}
theorem SheafPull.pull_map (s : F' ⟶ F) (i : W ⟶ (Opens.map f).obj V) (x : Sheaf.H'.{u} F' n V) :
    pull.{u, u} f φ n i (map s n V x) = pull.{u, u} f (s ≫ φ) n i x :=
  sitePull_map _ _ _ n _ x
theorem SheafPull.map_pull (s : G ⟶ G') (i : W ⟶ (Opens.map f).obj V) (x : Sheaf.H'.{u} F n V) :
    map s n W (pull.{u, u} f φ n i x) = pull.{u, u} f (φ ≫ (push f).map s) n i x :=
  map_sitePull _ _ _ n _ x
end Space
section Morphism
variable {X Y : Scheme.{u}} {g : Y ⟶ X}
theorem smulHom_pushforward (g : Y ⟶ X) (G : Y.Modules) (r : Γ(X, ⊤)) :
    smulHom ((Scheme.Modules.pushforward g).obj G) r =
      (Scheme.Modules.pushforward g).map (smulHom G (g.appTop r)) := by
  refine Scheme.Modules.hom_ext _ _ fun W => ?_
  ext x
  have h : g.app W (restrictGlobal X W r) = restrictGlobal Y (g ⁻¹ᵁ W) (g.appTop r) :=
    ConcreteCategory.congr_hom (g.naturality (homOfLE le_top : W ⟶ ⊤).op) _
  exact congrArg (fun a : Γ(Y, g ⁻¹ᵁ W) => (a • (show Γ(G, g ⁻¹ᵁ W) from x) : Γ(G, g ⁻¹ᵁ W))) h
section Pull
variable {F F' : X.Modules} {G G' : Y.Modules}
def toAbSheafPush (φ : F ⟶ (Scheme.Modules.pushforward g).obj G) :
    (toAbSheaf X).obj F ⟶ (SheafPull.push g.base).obj ((toAbSheaf Y).obj G) :=
  (toAbSheaf X).map φ
theorem toAbSheafPush_comp (s : F' ⟶ F) (φ : F ⟶ (Scheme.Modules.pushforward g).obj G) :
    toAbSheafPush (s ≫ φ) = (toAbSheaf X).map s ≫ toAbSheafPush φ := rfl
theorem toAbSheafPush_comp_map (φ : F ⟶ (Scheme.Modules.pushforward g).obj G) (s : G ⟶ G') :
    toAbSheafPush (φ ≫ (Scheme.Modules.pushforward g).map s) =
      toAbSheafPush φ ≫ (SheafPull.push g.base).map ((toAbSheaf Y).map s) := rfl
variable {R : Type v} [CommRing R] [Algebra R Γ(X, ⊤)] {S : Type t} [CommRing S]
  [Algebra S Γ(Y, ⊤)] {σ : R →+* S}
  (hσ : ∀ r, g.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap S Γ(Y, ⊤) (σ r))
def cohOn.pull (φ : F ⟶ (Scheme.Modules.pushforward g).obj G) {V : X.Opens} {W : Y.Opens}
    (h : W ≤ g ⁻¹ᵁ V) (n : ℕ) : cohOn F V n →ₛₗ[σ] cohOn G W n where
  toFun x := (cohOn.toH' G W n).symm (SheafPull.pull.{u, u} g.base
    (toAbSheafPush φ) n (homOfLE h) (cohOn.toH' F V n x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' r x := by
    have e : smulHom F (algebraMap R Γ(X, ⊤) r) ≫ φ = φ ≫ (Scheme.Modules.pushforward g).map
        (smulHom G (algebraMap S Γ(Y, ⊤) (σ r))) := by
      rw [smulHom_comp, smulHom_pushforward, hσ]
    have h₁ := SheafPull.pull_map g.base (toAbSheafPush φ) n
      ((toAbSheaf X).map (smulHom F (algebraMap R Γ(X, ⊤) r))) (homOfLE h) (cohOn.toH' F V n x)
    have h₂ := SheafPull.map_pull g.base (toAbSheafPush φ) n
      ((toAbSheaf Y).map (smulHom G (algebraMap S Γ(Y, ⊤) (σ r)))) (homOfLE h) (cohOn.toH' F V n x)
    rw [← toAbSheafPush_comp, e] at h₁
    rw [← toAbSheafPush_comp_map] at h₂
    apply (cohOn.toH' G W n).injective
    rw [AddEquiv.apply_symm_apply, cohOn.toH'_smul, cohOn.toH'_smul, AddEquiv.apply_symm_apply]
    exact h₁.trans h₂.symm
variable (φ : F ⟶ (Scheme.Modules.pushforward g).obj G) {V V' : X.Opens} {W W' : Y.Opens} {n : ℕ}
theorem cohOn.pull_bijective_of_toAbSheaf (h : W ≤ g ⁻¹ᵁ V)
    (H : Function.Bijective (SheafPull.pull.{u, u} g.base (toAbSheafPush φ) n (homOfLE h))) :
    Function.Bijective (cohOn.pull hσ φ h n) :=
  (cohOn.toH' G W n).symm.bijective.comp (H.comp (cohOn.toH' F V n).bijective)
theorem higherDirectImagesVanish_of_isAffineHom (g : Y ⟶ X) [IsAffineHom g] (G : Y.Modules)
    [G.IsQuasicoherent] :
    SheafPull.HigherDirectImagesVanish.{u} g.base ((toAbSheaf Y).obj G) :=
  SheafPull.higherDirectImagesVanish_of_basis _ _ fun V x hx => by
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
    exact ⟨W, hWV, hxW, fun n hn =>
      cohOn.subsingleton_of_isAffineOpen G (IsAffineOpen.preimage hW g) hn⟩
variable (G V n) in

theorem cohOn.pull_id_bijective [IsAffineHom g] [G.IsQuasicoherent] :
    Function.Bijective (cohOn.pull hσ (𝟙 ((Scheme.Modules.pushforward g).obj G))
      (le_refl (g ⁻¹ᵁ V)) n) :=
  cohOn.pull_bijective_of_toAbSheaf hσ _ _
    (SheafPull.pushComparison_bijective.{u, u} (higherDirectImagesVanish_of_isAffineHom g G) n V)
variable (F n) in

theorem cohOn.pull_restrict_bijective [IsOpenImmersion g] (h : W ≤ g ⁻¹ᵁ V) (h' : V ≤ g ''ᵁ W) :
    Function.Bijective
      (cohOn.pull hσ (G := F.restrict g) ((Scheme.Modules.restrictAdjunction g).unit.app F) h n) :=
  cohOn.pull_bijective_of_toAbSheaf hσ _ _
    (SheafPull.pull_restrUnit_bijective.{u, u} g.isOpenEmbedding ((toAbSheaf X).obj F) n
      (homOfLE h) h')
end Pull
section Linear
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [Algebra R Γ(Y, ⊤)]
  (hg : ∀ r, g.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) r)
section Push
variable [IsAffineHom g] (G : Y.Modules) [G.IsQuasicoherent]
def cohOn.pushforwardEquiv (V : X.Opens) (n : ℕ) :
    cohOn ((Scheme.Modules.pushforward g).obj G) V n ≃ₗ[R] cohOn G (g ⁻¹ᵁ V) n :=
  LinearEquiv.ofBijective _ (cohOn.pull_id_bijective G (σ := RingHom.id R) hg V n)
def coh.pushforwardEquiv (n : ℕ) :
    coh ((Scheme.Modules.pushforward g).obj G) n ≃ₗ[R] coh G n :=
  cohOn.pushforwardEquiv R hg G ⊤ n
end Push
section Restrict
variable [IsOpenImmersion g] (F : X.Modules)
def cohOn.restrictEquiv {V : X.Opens} {W : Y.Opens} (h : g ''ᵁ W = V) (n : ℕ) :
    cohOn F V n ≃ₗ[R] cohOn (F.restrict g) W n :=
  LinearEquiv.ofBijective _ (cohOn.pull_restrict_bijective F (σ := RingHom.id R) hg n
    ((g.preimage_image_eq W).ge.trans (g.preimage_mono h.le)) h.ge)
end Restrict
end Linear
end Morphism
end GlobalTheory


