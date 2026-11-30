-- Prove2me | Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:32.012436+00:00
-- url     : https://prove2.me/theorems/4b8154c5-a2ff-598b-9f54-4cfb1f653ce8
-- title:
--   Canonical Of Abelian De Rham
-- statement:
--   Definitions and structural lemmas for Canonical Of Abelian De Rham, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CanonicalOfAbelianDeRham.lean

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Published
namespace GrothendieckMessing
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R}
theorem redMor {π : R →+* R₀} {A₀ : Over (Sp R₀)} [GrpObj A₀] {A : Over (Sp R)} [GrpObj A]
    {i : A₀.left ⟶ A.left} (h : IsGrpPullback A₀ A (spMap π) i) :
    GrpMor (dp0 R) (𝟙 _) A (dp0 R₀) (𝟙 _) A₀ π (spMap π) i :=
  GrpMor.of_isGrpPullback (isDPMorphism_of_eq_bot _ rfl _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) h
def IsAdmissible {π : R →+* R₀} {A₀ : Over (Sp R₀)} [GrpObj A₀] {A : Over (Sp R)} [GrpObj A]
    {i : A₀.left ⟶ A.left} (h : IsGrpPullback A₀ A (spMap π) i) (F : Submodule R (HdR A)) : Prop :=
  (∃ N : Submodule R (HdR A), IsCompl F N) ∧
    ∀ y : HdR A₀, y ∈ Fil A₀ ↔ ∃ x ∈ F, (redMor h).Corr x y
variable (κ : DividedPowers I) (π : R →+* R₀)
def Canonical : Prop :=
  ∀ (g : ℕ) (A₀ : Over (Sp R₀)) [GrpObj A₀] (A : Over (Sp R)) [GrpObj A] (i : A₀.left ⟶ A.left)
    (h : IsGrpPullback A₀ A (spMap π) i), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
    Function.Bijective (liftMor κ h).pull ∧ IsAdmissible h (Fil A)
def LiftObj : Prop :=
  ∀ (g : ℕ) (A₀ : Over (Sp R₀)) [GrpObj A₀] (A' : Over (Sp R)) [GrpObj A'] (i' : A₀.left ⟶ A'.left)
    (h' : IsGrpPullback A₀ A' (spMap π) i'), IsAbelianScheme A' →
    SmoothOfRelativeDimension g A'.hom →
    ∀ F : Submodule R (HdR A'), IsAdmissible h' F →
      ∃ (A : Over (Sp R)) (_ : GrpObj A) (i : A₀.left ⟶ A.left)
        (h : IsGrpPullback A₀ A (spMap π) i), IsAbelianScheme A ∧
        SmoothOfRelativeDimension g A.hom ∧ liftFil κ h = F.comap (crysToDR κ h')
def LiftHom : Prop :=
  ∀ (g : ℕ) (A₀ : Over (Sp R₀)) [GrpObj A₀] (A : Over (Sp R)) [GrpObj A] (i : A₀.left ⟶ A.left)
    (h : IsGrpPullback A₀ A (spMap π) i), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
  ∀ (g' : ℕ) (B₀ : Over (Sp R₀)) [GrpObj B₀] (B : Over (Sp R)) [GrpObj B] (j : B₀.left ⟶ B.left)
    (k : IsGrpPullback B₀ B (spMap π) j), IsAbelianScheme B → SmoothOfRelativeDimension g' B.hom →
  ∀ (f₀ : A₀ ⟶ B₀) [IsMonHom f₀], (∀ d ∈ liftFil κ h, push κ (spMap π) f₀ d ∈ liftFil κ k) →
    ∃! f : A ⟶ B, IsMonHom f ∧ i ≫ f.left = f₀.left ≫ j
def At : Prop := Canonical κ π ∧ LiftObj κ π ∧ LiftHom κ π
end GrothendieckMessing
def GrothendieckMessing : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (R : Type) [CommRing R], IsNilpotent (p : R) →
    ∀ (I : Ideal R) (κ : DividedPowers I), IsNilDP κ →
    ∀ (R₀ : Type) [CommRing R₀] (π : R →+* R₀), Function.Surjective π → RingHom.ker π = I →
      GrothendieckMessing.At κ π
namespace GrothendieckMessing
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I}
  {π : R →+* R₀} {g g' : ℕ} {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀] [GrpObj B₀]
  {A A' B : Over (Sp R)} [GrpObj A] [GrpObj A'] [GrpObj B]
  {i : A₀.left ⟶ A.left} {i' : A₀.left ⟶ A'.left} {j : B₀.left ⟶ B.left}
theorem crysRedMor (κ : DividedPowers I) (hI : RingHom.ker π = I) (A₀ : Over (Sp R₀)) [GrpObj A₀] :
    GrpMor κ (spMap π) A₀ (dp0 R₀) (𝟙 _) A₀ π (𝟙 _) (Over.Hom.left (𝟙 A₀)) := by
  refine GrpMor.of_hom ?_ (Category.id_comp _).symm (𝟙 A₀)
  have z : ∀ a ∈ I, π a = 0 := fun a ha ↦ RingHom.mem_ker.1 (hI ▸ ha)
  refine (isDPMorphism_iff _ _ _).2 ⟨Ideal.map_le_iff_le_comap.2 fun a ha ↦ z a ha, fun n hn a ha ↦ ?_⟩
  rw [z a ha, z _ (κ.dpow_mem hn ha), dpow_eval_zero _ hn]
end GrothendieckMessing
end GlobalTheory.Published


