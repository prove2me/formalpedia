-- Prove2me | Definitions.hex_a7.hex_c8.Def_RPLib_FX_EtArtinVan_006
-- name    : RPLib_FX_EtArtinVan_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:39:30.949995+00:00
-- url     : https://prove2.me/theorems/a7c85f71-bb0f-5448-821a-07abaa398e00
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 006
-- statement:
--   File 006 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Stalk`: S4-EtSheaves, part 1: etale sheaves of `Λ`-modules, geometric points and stalks
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
--   * `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
--   * `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
--   * `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
--   * `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
--   * `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
--   * `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
--   * `S4.Def_RP_EtCompact_CechAff`: S4-EtCompact: the Cech nerve of an arrow between affine etale objects is affine (O8c (B), file C3)
--   * `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
--   * `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--   * `S4.Def_RP_EtCompact_SuppFin`: S4-EtCompact: supports of sections of sheaves supported on closed points (O8c (B), file C6b)
--   * `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
--   * `S4.Def_RP_EtArtinVan_KumCl`: S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group
--   * `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
--   * `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
--   * `S4.Def_RP_EtPBC_A_FinGenA`: S4-EtPBC-A, M4(A): finitely many generating sections over AFFINE etale `P`-schemes
--   * `S4.Def_RP_EtPBC_A_EFin`: S4-EtPBC-A, M4(E), EFin: geometric fibres of quasi-compact etale objects are finite
--   * `S4.Def_RP_EtPBC_A_EGeoB`: S4-EtPBC-A, M4(E), EGeoB: a splitting neighbourhood of a geometric point and its sections
--   * `S4.Def_RP_EtPBC_A_O2MVo`: S4-EtPBC-A, O2 (MV route), MVo: Mayer-Vietoris for an open `U ⊆ P` and `W : P.Etale`
--   * `S4.Def_RP_EtPBC_A_O2Tr1`: S4-EtPBC-A, O2 M6b (O2Tr1): the trace section of a separated etale `W` of constant degree over an open
--   * `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_4c.hex_48.Def_RPLib_FX_EtArtinVan_003
import Definitions.hex_7b.hex_32.Def_RPLib_FX_EtArtinVan_004

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 006

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Stalk`: S4-EtSheaves, part 1: etale sheaves of `Λ`-modules, geometric points and stalks
* `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
* `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
* `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
* `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
* `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
* `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
* `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
* `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
* `S4.Def_RP_EtCompact_CechAff`: S4-EtCompact: the Cech nerve of an arrow between affine etale objects is affine (O8c (B), file C3)
* `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
* `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
* `S4.Def_RP_EtCompact_SuppFin`: S4-EtCompact: supports of sections of sheaves supported on closed points (O8c (B), file C6b)
* `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
* `S4.Def_RP_EtArtinVan_KumCl`: S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group
* `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
* `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
* `S4.Def_RP_EtPBC_A_FinGenA`: S4-EtPBC-A, M4(A): finitely many generating sections over AFFINE etale `P`-schemes
* `S4.Def_RP_EtPBC_A_EFin`: S4-EtPBC-A, M4(E), EFin: geometric fibres of quasi-compact etale objects are finite
* `S4.Def_RP_EtPBC_A_EGeoB`: S4-EtPBC-A, M4(E), EGeoB: a splitting neighbourhood of a geometric point and its sections
* `S4.Def_RP_EtPBC_A_O2MVo`: S4-EtPBC-A, O2 (MV route), MVo: Mayer-Vietoris for an open `U ⊆ P` and `W : P.Etale`
* `S4.Def_RP_EtPBC_A_O2Tr1`: S4-EtPBC-A, O2 M6b (O2Tr1): the trace section of a separated etale `W` of constant degree over an open
* `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_Stalk =====
section

/-!
# S4-EtSheaves, part 1: etale sheaves of `Λ`-modules, geometric points and stalks

`EtSh Λ X` is the category of sheaves of `Λ`-modules on Mathlib's small etale site of `X`
(abelian, Grothendieck, with sheafification: `Mathlib/AlgebraicGeometry/Sites/AffineEtale.lean`).
A geometric point is a morphism `Spec Ω ⟶ X` with `Ω` separably closed; it is a point of the site
(`Scheme.pointSmallEtale`), and the stalk functor is its fibre functor. Stalks are exact and the
geometric points `geomPtAt x` (one over each `x : X`, `Ω` a separable closure of `κ(x)`) form a
conservative family, so isomorphisms, zero objects and exactness are detected on stalks.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace GeomPt

end GeomPt

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- A morphism of etale sheaves is an isomorphism iff it is so on all stalks. -/
theorem isIso_iff_stalk {F G : EtSh Λ X} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ x : X, IsIso (((geomPtAt x).stalkF Λ).map φ) := by
  constructor
  · intro _ x; infer_instance
  · intro h
    have : ∀ i : (ObjectProperty.ofObj (fun x : X => (geomPtAt x).point)).FullSubcategory,
        IsIso ((i.obj.sheafFiber (A := ModuleCat.{u} Λ)).map φ) := by
      rintro ⟨Φ, hΦ⟩
      cases hΦ with
      | mk x => exact h x
    exact ((conservative X).jointlyReflectIsomorphisms (ModuleCat.{u} Λ)).isIso φ

/-- Monomorphisms are detected on stalks. -/
theorem mono_iff_stalk {F G : EtSh Λ X} (φ : F ⟶ G) :
    Mono φ ↔ ∀ x : X, Mono (((geomPtAt x).stalkF Λ).map φ) := by
  constructor
  · intro _ x; infer_instance
  · intro h
    have : ∀ i : (ObjectProperty.ofObj (fun x : X => (geomPtAt x).point)).FullSubcategory,
        Mono ((i.obj.sheafFiber (A := ModuleCat.{u} Λ)).map φ) := by
      rintro ⟨Φ, hΦ⟩
      cases hΦ with
      | mk x => exact h x
    exact ((conservative X).jointlyReflectMonomorphisms (ModuleCat.{u} Λ)).mono φ

/-- Epimorphisms are detected on stalks. -/
theorem epi_iff_stalk {F G : EtSh Λ X} (φ : F ⟶ G) :
    Epi φ ↔ ∀ x : X, Epi (((geomPtAt x).stalkF Λ).map φ) := by
  constructor
  · intro _ x; infer_instance
  · intro h
    have : ∀ i : (ObjectProperty.ofObj (fun x : X => (geomPtAt x).point)).FullSubcategory,
        Epi ((i.obj.sheafFiber (A := ModuleCat.{u} Λ)).map φ) := by
      rintro ⟨Φ, hΦ⟩
      cases hΦ with
      | mk x => exact h x
    exact ((conservative X).jointlyReflectEpimorphisms (ModuleCat.{u} Λ)).epi φ

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Hom =====
section

/-!
# S4-EtSheaves, part 7: the internal Hom of etale sheaves

For etale sheaves `F`, `G` of `Λ`-modules on `X`, `homSh F G` is the sheaf `V ↦ Hom(F|_V, G|_V)`
(Mathlib's `presheafHom`: morphisms of the restrictions to `Over V`), shrunk to `Type u`. These hom
sets are small because `Over V ≌ V.left.Etale` (`overOf`) and etale sheaves on `V.left` form a
Grothendieck abelian category. `dualSh F = Hom(F, Λ_X)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}}

variable {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

instance reflectsLimitsOfShape_forgetUlift (J : Type (u + 1)) [Category.{u} J] :
    ReflectsLimitsOfShape J (forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u}) where

instance reflectsLimitsOfSize_forgetUlift :
    ReflectsLimitsOfSize.{u, u + 1} (forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u}) where

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GalEt =====
section

/-!
# S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)

Let a finite group `G` act on `B` with `A = B^G` (`IsGaloisGroup G A B`), `A → B` injective and finite, and every
inertia group at a maximal ideal of `B` trivial. Then (Chase-Harrison-Rosenberg, Thm 1.3):

* `exists_chr`: there are `x y : Fin n → B` with `∑ x_i y_i = 1` and `∑ x_i σ(y_i) = 0` for `σ ≠ 1` (`CHR`);
* `projective`: `B` is a projective `A`-module (dual basis `b = ∑ tr(y_i b) x_i`, `sum_trL_smul`);
* `phi_injective`, `phi_surjective`, `torsorEquiv`: `B ⊗_A B ≅ Π_G B`, `b ⊗ b' ↦ (b σ(b'))_σ`;
* `formallyUnramified`, HEADLINE `etale`: `A → B` is etale.

For a `GalCover` `C` this gives `GalCover.etale C : Algebra.Etale A C.B`, the scheme form `GalCover.etale_spec`, and
the torsor isomorphism `GalCover.torsorEquiv C : C.B ⊗[A] C.B ≃ₐ[A] (C.G → C.B)`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves

namespace GalEt

section Pair

variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B]

/-- CHR (2): trivial inertia at the maximal ideals gives CHR elements (product of the pairs over `σ ≠ 1`). -/
theorem exists_chr [Finite G] (hI : ∀ m : Ideal B, m.IsMaximal → m.inertia G = ⊥) :
    ∃ (n : ℕ) (x y : Fin n → B), CHR G x y := by
  classical
  have := Fintype.ofFinite G
  choose n a b hab using fun τ : {τ : G // τ ≠ 1} => exists_pair hI τ.2
  let x : ((τ : {τ : G // τ ≠ 1}) → Fin (n τ)) → B := fun f => ∏ τ, a τ (f τ)
  let y : ((τ : {τ : G // τ ≠ 1}) → Fin (n τ)) → B := fun f => ∏ τ, b τ (f τ)
  obtain ⟨N, x', y', h⟩ := exists_fin_of_fintype x y
  have hprod : ∀ σ : G, ∑ i, x' i * σ • y' i = ∏ τ, ∑ j, a τ j * σ • b τ j := by
    intro σ
    calc ∑ i, x' i * σ • y' i = ∑ f, x f * σ • y f := h (fun u v => u * σ • v)
      _ = ∑ f : ((τ : {τ : G // τ ≠ 1}) → Fin (n τ)), ∏ τ, a τ (f τ) * σ • b τ (f τ) :=
          Finset.sum_congr rfl fun f _ => by
            simp only [x, y, Finset.smul_prod', Finset.prod_mul_distrib]
      _ = ∏ τ, ∑ j, a τ j * σ • b τ j := (Fintype.prod_sum (fun τ j => a τ j * σ • b τ j)).symm
  refine ⟨N, x', y', ⟨?_, fun σ hσ => ?_⟩⟩
  · have h1 := hprod 1
    simp only [one_smul] at h1
    rw [h1]
    exact Finset.prod_eq_one fun τ _ => by simpa only [one_smul] using (hab τ).1
  · rw [hprod σ]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨σ, hσ⟩) (hab ⟨σ, hσ⟩).2

end Pair

section Trace

end Trace

section Torsor

end Torsor

section Etale

end Etale

end GalEt

end RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

theorem exists_chr : ∃ (n : ℕ) (x y : Fin n → C.B), EtSheaves.GalEt.CHR C.G x y :=
  EtSheaves.GalEt.exists_chr fun m hm => C.unramified m hm.isPrime

end RamanujanPetersson.GalCover

end

end

-- ===== S4.Def_RP_EtSheaves_GalAct =====
section

/-!
# S4-EtSheaves, part 23: the Galois action on stalks

An automorphism `τ` of `Spec Ω` over `X` is an endomorphism of the point `s` of the small etale site (lifts
`a ↦ τ ≫ a`), so it acts on the stalk functor (`stalkAut`, contravariantly in `τ`). At the geometric point
`geomPtAt x` (`Ω` a separable closure of `κ(x)`) every `σ ∈ Gal(Ω/κ(x))` gives `Spec σ` over `X`, and
`σ ↦ (Spec σ)^*` is a representation `galRep F x` of `Gal(Ω/κ(x))` on `F_x̄`, natural in `F`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace GeomPt

variable {X : Scheme.{u}} (s : GeomPt X)

theorem autHom_id (h : 𝟙 (Spec (CommRingCat.of s.Ω)) ≫ s.pt = s.pt) : s.autHom (𝟙 _) h = 𝟙 _ := by
  apply GrothendieckTopology.Point.hom_ext
  ext U a
  change Over.homMk (𝟙 _) h ≫ a = a
  rw [← Category.id_comp a]
  congr 1

theorem autHom_comp {τ₁ τ₂ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (h₁ : τ₁ ≫ s.pt = s.pt) (h₂ : τ₂ ≫ s.pt = s.pt) (h : (τ₁ ≫ τ₂) ≫ s.pt = s.pt) :
    s.autHom (τ₁ ≫ τ₂) h = s.autHom τ₁ h₁ ≫ s.autHom τ₂ h₂ := by
  have key := Over.homMk_comp (U := CategoryTheory.Over.mk s.pt) (V := CategoryTheory.Over.mk s.pt)
    (W := CategoryTheory.Over.mk s.pt) τ₁ τ₂ h₁ h₂
  apply GrothendieckTopology.Point.hom_ext
  ext U a
  change Over.homMk (τ₁ ≫ τ₂) h ≫ a =
    (Over.homMk τ₁ h₁ : CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt) ≫
      (Over.homMk τ₂ h₂ : CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt) ≫ a
  rw [key]
  exact Category.assoc _ _ _

variable (Λ : Type u) [CommRing Λ]

/-- The action of `τ` on stalks. -/
def stalkAut (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt) :
    s.stalkF Λ ⟶ s.stalkF Λ :=
  GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) (s.autHom τ hτ)

end GeomPt

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GalCont =====
section

/-!
# S4-EtSheaves, part 24: the Galois action on stalks is continuous

Residue field extensions of formally unramified morphisms locally of finite type are finite
(`residueField_finite`). Every element `v` of a stalk `F_x̄` comes from a section over an etale `U → X` and a
lift `a : Spec Ω → U`; `a` factors through `Spec κ(u)` with `κ(u)/κ(x)` finite, so every `σ` fixing the image of
`κ(u)` in `Ω` fixes `v`. Hence every element of `F_x̄` has an open stabilizer for the Krull topology
(`exists_open_fix`): `F_x̄` is a discrete `Gal(κ(x)^sep/κ(x))`-module.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace GeomPt

variable {X : Scheme.{u}} (s : GeomPt X) (Λ : Type u) [CommRing Λ]

/-- `τ` fixes the lift `a` when `τ ≫ a = a`. -/
theorem autHom_app_eq (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω))
    (hτ : τ ≫ s.pt = s.pt) {U : X.Etale} (a : s.point.fiber.obj U)
    (h : τ ≫ (s.liftOf a).left = (s.liftOf a).left) : (s.autHom τ hτ).hom.app U a = a := by
  change (Over.homMk τ hτ : CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt) ≫ s.liftOf a =
    s.liftOf a
  exact Over.OverMorphism.ext h

end GeomPt

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GalFV =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`

Every geometric point `s` of `X = Spec A` lifts to `Y = Spec B` (`exists_lift`); for a lift `l`, the stalk of `F_V`
at `s` is `V` (`stalkFVAt`), an automorphism `τ` of `Spec Ω` over `X` moves `l` by a unique `actOfL τ ∈ G`
(`actOfL_eq_iff`, multiplicative: `actOfL_comp`) and acts on the stalk by `ρ (actOfL τ)` (`stalkAut_stalkFVAt`).
At `x̄ = geomPtAt x` this gives a hom `galFV : Gal(κ(x)^sep/κ(x)) →* G` with open kernel (`isOpen_ker_galFV`, via
the regular representation and discreteness of stalks), and the Galois representation on `(F_V)_x̄` is
`ρ ∘ galFV` (`galRep_FV`, `stalkFVAt_galRep`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

section Act

end Act

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V] (ρ : Representation Λ C.G V)

theorem iso_conj {M N : ModuleCat Λ} (e : M ≅ N) (f : M → M) (g : N → N)
    (h : ∀ u, f (e.inv.hom u) = e.inv.hom (g u)) (w : M) : e.hom.hom (f w) = g (e.hom.hom w) := by
  calc e.hom.hom (f w) = e.hom.hom (f (e.inv.hom (e.hom.hom w))) := by rw [iso_hom_inv_apply Λ e w]
    _ = e.hom.hom (e.inv.hom (g (e.hom.hom w))) := by rw [h]
    _ = g (e.hom.hom w) := iso_inv_hom_apply Λ e _

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_SpecPt =====
section

/-!
# S4-EtSheaves, part 29: geometric points of the spectrum of a field

Let `X` be a scheme with `X.fromSpecResidueField x0` an isomorphism ("`X = Spec κ(x0)`"), `Ω` the separable closure
of `κ(x0)` and `Γ = Gal(Ω/κ(x0))`, acting on the fibre functor of `geomPtAt x0` by `a ↦ Spec σ ≫ a` (`galAct`).
For an etale `X`-scheme `Spec R` with `R` a field, `Γ` acts transitively on the fibre (`fiber_transitive`: lifts are
`κ(x0)`-embeddings `R → Ω`, which differ by an automorphism of the normal extension `Ω`). Every fibre element over `U`
comes from the residue-field object `Spec κ(u) → U` (`exists_nbhd`), and a finite subextension `E ⊆ Ω` gives the
etale object `specObj E` whose base point `specPt E` is fixed only by the fixing subgroup of `E`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)]

include x0 in
theorem etale_res (U : X.Etale) (u : U.left) : Etale (U.left.fromSpecResidueField u ≫ U.hom) := by
  haveI := isIso_fromSpecResidueField x0 (U.hom.base u)
  haveI := etale_residueFieldMap U.hom u
  have e : U.left.fromSpecResidueField u ≫ U.hom =
      Spec.map (U.hom.residueFieldMap u) ≫ X.fromSpecResidueField (U.hom.base u) :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (f := U.hom) (x := u)).symm
  rw [e]
  infer_instance

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_SkyG =====
section

/-!
# S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point

For a point `Φ` of the small etale site of `X`, a family `act σ` of endomorphisms of its fibre functor and a family
`ρ σ` of linear endomorphisms of a module `M`, the maps `β : Φ.fiber.obj U → M` with `β (act σ a) = ρ σ (β a)` form a
sheaf `skyG` (glued along the jointly surjective fibres of a covering, well defined because `Φ.fiber.Elements` is
cofiltered). Evaluation at a fibre element gives `evG : (skyG)_Φ ⟶ M`, and a sheaf whose germs are equivariant maps to
`skyG` by `unitG` with `evG ∘ (unitG)_Φ = id`. Used for Galois descent over a field (O9).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} (Φ : GrothendieckTopology.Point.{u} (Scheme.smallEtaleTopology X)) {Γ : Type u}
  (act : Γ → (Φ.fiber ⟶ Φ.fiber)) (Λ : Type u) [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Γ → (M →ₗ[Λ] M))

/-- The presheaf of equivariant maps. -/
def skyPre : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj U := ModuleCat.of Λ (eqSub Φ act Λ ρ U.unop)
  map f := ModuleCat.ofHom (eqRes Φ act Λ ρ f.unop)
  map_id U := ModuleCat.hom_ext (LinearMap.ext fun β => Subtype.ext (funext fun a =>
    congrArg β.1 (FunctorToTypes.map_id_apply Φ.fiber a)))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun β => Subtype.ext (funext fun a =>
    congrArg β.1 (FunctorToTypes.map_comp_apply Φ.fiber g.unop f.unop a)))

theorem isSheaf_skyPre : Presheaf.IsSheaf (Scheme.smallEtaleTopology X) (skyPre Φ act Λ ρ) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u})
    ((isSheaf_iff_isSheaf_of_type (J := Scheme.smallEtaleTopology X)
      (P := skyPre Φ act Λ ρ ⋙ forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u})).2 ?_)
  intro U R hR x hx
  have W : ∀ {V₁ V₂ : X.Etale} (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) (h₁ : R f₁) (h₂ : R f₂)
      (b₁ : Φ.fiber.obj V₁) (b₂ : Φ.fiber.obj V₂), Φ.fiber.map f₁ b₁ = Φ.fiber.map f₂ b₂ →
        (x f₁ h₁).down.1 b₁ = (x f₂ h₂).down.1 b₂ := by
    intro V₁ V₂ f₁ f₂ h₁ h₂ b₁ b₂ e
    let e₁ : Φ.fiber.elementsMk V₁ b₁ ⟶ Φ.fiber.elementsMk U (Φ.fiber.map f₂ b₂) :=
      CategoryOfElements.homMk _ _ f₁ e
    let e₂ : Φ.fiber.elementsMk V₂ b₂ ⟶ Φ.fiber.elementsMk U (Φ.fiber.map f₂ b₂) :=
      CategoryOfElements.homMk _ _ f₂ rfl
    obtain ⟨w, g₁, g₂, hg⟩ := IsCofiltered.cospan e₁ e₂
    have hv : g₁.1 ≫ f₁ = g₂.1 ≫ f₂ := congrArg Subtype.val hg
    have hc := congrArg (fun t => t.down.1 w.2) (hx g₁.1 g₂.1 h₁ h₂ hv)
    change (x f₁ h₁).down.1 (Φ.fiber.map g₁.1 w.2) = (x f₂ h₂).down.1 (Φ.fiber.map g₂.1 w.2) at hc
    rwa [g₁.2, g₂.2] at hc
  choose V f hf b hb using fun a : Φ.fiber.obj U => Φ.jointly_surjective R hR a
  let β : Φ.fiber.obj U → M := fun a => (x (f a) (hf a)).down.1 (b a)
  have hβ : ∀ {V' : X.Etale} (g : V' ⟶ U) (hg : R g) (c : Φ.fiber.obj V'),
      β (Φ.fiber.map g c) = (x g hg).down.1 c := fun g hg c => W (f _) g (hf _) hg (b _) c (hb _)
  have hmem : β ∈ eqSub Φ act Λ ρ U := (mem_eqSub Φ act Λ ρ _).2 fun σ a => by
    have e1 : (act σ).app U a = Φ.fiber.map (f a) ((act σ).app (V a) (b a)) := by
      rw [← NatTrans.naturality_apply, hb a]
    rw [e1, hβ (f a) (hf a)]
    exact (mem_eqSub Φ act Λ ρ _).1 (x (f a) (hf a)).down.2 σ _
  refine ⟨ULift.up ⟨β, hmem⟩, fun Y g hg => ?_, fun t ht => ?_⟩
  · apply ULift.ext
    apply Subtype.ext
    funext c
    exact hβ g hg c
  · apply ULift.ext
    apply Subtype.ext
    funext a
    change t.down.1 a = β a
    calc t.down.1 a = t.down.1 (Φ.fiber.map (f a) (b a)) := by rw [hb a]
      _ = (x (f a) (hf a)).down.1 (b a) := congrArg (fun t => t.down.1 (b a)) (ht (f a) (hf a))

section Unit

end Unit

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_FibPt =====
section

/-!
# S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)

`x : X`, `x̄ = geomPtAt x` with `Ω = κ(x)^sep`, `W : X.Etale`, `a` a point of the fibre of `x̄` over `W`.

* `exists_conj`: two embeddings of a field `L/F` into a normal `Ω/F` are conjugate under `Gal(Ω/F)`;
* **`exists_galAct_eq`**: if `W` has a single point, `Gal x` acts transitively on the fibre over `W`
  (a fibre point is a point `u ∈ W` and a `κ(x)`-embedding `κ(u) → Ω`, `SpecToEquivOfField`);
* for `W = g^* V` (`g : X ⟶ U`) and `e : V ⟶ Spec B` a monomorphism: `phi x g V e a : B →+* Ω`, the ring map of
  `Spec Ω → W → V → Spec B`; `phi_galAct`: `phi (σ a) = σ ∘ phi a`; **`galAct_eq_of_phi`**: `σ ∘ phi a = phi a`
  implies `σ a = a`; `phi_comp`: on `B`'s structure map, `phi a` is the ring map of `Spec Ω → X → U = Spec A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.FibPt

open RamanujanPetersson.EtSheaves

variable {X : Scheme.{u}} (x : X)

section Phi

end Phi

theorem phi_comp {B A : CommRingCat.{u}} {g : X ⟶ Spec A} {V : (Spec A).Etale} {e : V.left ⟶ Spec B}
    (φB : A ⟶ B) (he : e ≫ Spec.map φB = V.hom) (a : (geomPtAt x).point.fiber.obj ((etPull g).obj V)) :
    φB ≫ phi x g V e a = Spec.preimage ((geomPtAt x).pt ≫ g) :=
  preimage_comp x φB he _ (Over.w ((geomPtAt x).liftOf a))

end RamanujanPetersson.EtCompact.FibPt

end

end

-- ===== S4.Def_RP_EtCompact_CechH =====
section

/-!
# S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)

* `Cech.ExtraCodeg X`: maps `h_n : X[n+1] ⟶ X[n]` of a cosimplicial module with `δ₀ ≫ h = 𝟙` and
  `δ_{j+1} ≫ h = h ≫ δ_j`; **`Cech.ExtraCodeg.exactAt_succ`**: then the alternating coface complex is exact in
  every degree `n + 1` (the contracting homotopy `d h + h d = 𝟙`).
* `Cech.fib_ext`, `Cech.exists_fib`: an element of `Φ.fiber` of a finite wide pullback is determined by, and can be
  built from, compatible projections (`Φ.fiber` preserves finite limits).
* `Cech.cons`: for a section `σ` of `Φ.fiber f`, prepending `σ (base x)` to `x`; `Cech.δ_zero_cons`,
  `Cech.δ_succ_cons`: the extra degeneracy identities on the fibres of `(Arrow.mk f).cechNerve`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe v u w

section Htpy

variable {Λ : Type u} [CommRing Λ] (X : CosimplicialObject (ModuleCat.{v} Λ))

variable {X}

/-- **Extra codegeneracies make the alternating coface complex exact in positive degrees.** -/
theorem ExtraCodeg.exactAt_succ (e : ExtraCodeg X) (n : ℕ) :
    ((alternatingCofaceMapComplex (ModuleCat.{v} Λ)).obj X).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  rintro (x : X.obj ⦋n + 1⦌) hx
  refine ⟨(e.h n).hom x, ?_⟩
  have hx' : (AlternatingCofaceMapComplex.objD X (n + 1)).hom x = 0 := by
    rw [← d_eq]; exact hx
  have h1 : (e.h (n + 1)).hom ((AlternatingCofaceMapComplex.objD X (n + 1)).hom x) =
      x - (AlternatingCofaceMapComplex.objD X n).hom ((e.h n).hom x) :=
    congrArg (fun φ => φ.hom x) (objD_comp_h e n)
  rw [hx', map_zero] at h1
  show (((alternatingCofaceMapComplex (ModuleCat.{v} Λ)).obj X).d n (n + 1)).hom ((e.h n).hom x) = x
  rw [d_eq]
  exact (sub_eq_zero.1 h1.symm).symm

end Htpy

section Fib

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C] (P : C ⥤ Type w)
  [PreservesFiniteLimits P] {V W : C} (f : V ⟶ W)

variable {P f} (σ : P.obj W → P.obj V) (hσ : ∀ w, P.map f (σ w) = w)

omit [PreservesFiniteLimits P] in
theorem consFun_zero {n : ℕ} (x : P.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f))) :
    consFun σ x 0 = σ (P.map (WidePullback.base (fun _ : Fin (n + 1) => f)) x) :=
  Fin.cons_zero _ _

omit [PreservesFiniteLimits P] in
theorem consFun_succ {n : ℕ} (x : P.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f)))
    (j : Fin (n + 1)) : consFun σ x j.succ = P.map (WidePullback.π (fun _ : Fin (n + 1) => f) j) x :=
  Fin.cons_succ _ _ _

include hσ in
omit [PreservesFiniteLimits P] in
theorem consFun_spec {n : ℕ} (x : P.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f)))
    (j : Fin (n + 2)) :
    P.map f (consFun σ x j) = P.map (WidePullback.base (fun _ : Fin (n + 1) => f)) x := by
  induction j using Fin.cases with
  | zero => rw [consFun_zero]; exact hσ _
  | succ j => rw [consFun_succ, ← Functor.map_comp_apply, WidePullback.π_arrow]

end Fib

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_God =====
section

/-!
# S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)

For `F : EtSh Λ Y`, `god Λ F := ∏ₓ (x_*) (J_x)` with `J_x` an injective module containing the stalk `F_x`
(`x : Y`, geometric points `geomPtAt x`).
* `god Λ F` is injective; `godι Λ F : F ⟶ god Λ F` is a monomorphism.
* `cover_of_surjective`: a surjective etale arrow is a covering of the small etale site.
* **`god_cech_exactAt'`**: the Cech complex of a surjective etale arrow with values in `god Λ F` is exact in degrees
  `≥ 1`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology Opposite Simplicial
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable (Λ : Type u) [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

instance (x : Y) : Injective (godJ Λ F x) := inferInstanceAs (Injective (Injective.under _))

/-- The embedding of the stalk `F_x` into `J_x`. -/
def godm (x : Y) : (geomPtAt x).point.sheafFiber.obj F ⟶ godJ Λ F x := Injective.ι _

instance (x : Y) : Mono (godm Λ F x) := inferInstanceAs (Mono (Injective.ι _))

/-- The god sheaf `∏ₓ (x_*) (J_x)`. -/
abbrev god : EtSh Λ Y := ∏ᶜ fun x : Y => (geomPtAt x).point.skyscraperSheaf (godJ Λ F x)

instance (x : Y) : Injective ((geomPtAt x).point.skyscraperSheaf (godJ Λ F x)) :=
  Injective.injective_of_adjoint (geomPtAt x).point.skyscraperSheafAdjunction _

instance : Injective (god Λ F) := by
  dsimp only [god]; infer_instance

/-- The component of `godι` at `x`. -/
def godιx (x : Y) : F ⟶ (geomPtAt x).point.skyscraperSheaf (godJ Λ F x) :=
  (geomPtAt x).point.skyscraperSheafAdjunction.homEquiv F (godJ Λ F x) (godm Λ F x)

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_CechAff =====
section

/-!
# S4-EtCompact: the Cech nerve of an arrow between affine etale objects is affine (O8c (B), file C3)
* `nerve_isPullback`: the `(n+2)`-fold wide pullback is the pullback of the `(n+1)`-fold one along `f`.
* **`isAffine_cechNerve`**: for `f : V ⟶ W` in `Y.Etale` with `V.left`, `W.left` affine, every object of the
  Cech nerve of `f` has affine underlying scheme.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

section Gen

variable {C : Type*} [Category C] [HasFiniteWidePullbacks C] {V W : C} (f : V ⟶ W)

theorem nerve_isPullback (n : ℕ) :
    IsPullback (dropLast f n) (WidePullback.π (fun _ : Fin (n + 2) => f) (Fin.last (n + 1)))
      (WidePullback.base (fun _ : Fin (n + 1) => f)) f := by
  refine IsPullback.of_isLimit' (nerve_commSq f n) (PullbackCone.IsLimit.mk _
    (fun s => WidePullback.lift (s.fst ≫ WidePullback.base _)
      (Fin.lastCases s.snd fun j => s.fst ≫ WidePullback.π _ j) (fun j => by
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [Fin.lastCases_last]; exact s.condition.symm
        · rw [Fin.lastCases_castSucc, Category.assoc, WidePullback.π_arrow]))
    (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_))
  · refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [Category.assoc, WidePullback.lift_π, WidePullback.lift_π, Fin.lastCases_castSucc]
    · rw [Category.assoc, WidePullback.lift_base, WidePullback.lift_base]
  · rw [WidePullback.lift_π, Fin.lastCases_last]
  · refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [WidePullback.lift_π, Fin.lastCases_last]; exact h2
      · rw [WidePullback.lift_π, Fin.lastCases_castSucc, ← h1, Category.assoc, WidePullback.lift_π]
    · rw [WidePullback.lift_base, ← h1, Category.assoc, WidePullback.lift_base]

end Gen

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_Germ =====
section

/-!
# S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)

* `etale_lqf`: etale morphisms are locally quasi-finite.
* `exists_fib_over`, `exists_lift_fib`: fibre points over a given point, lifts of fibre points along etale arrows.
* **`fiber_eq_of_pt`**: if `Gal x` is trivial, a fibre point of `geomPtAt x` is determined by its underlying point.
* `ux F x : F ⟶ x̄_* F_x̄` (the unit of the skyscraper adjunction), `ux_π_apply` (its components are the germs),
  `pi_ext`, `ux_eq_zero_iff`, `germ_map`.
* **`eq_zero_of_germs`**: a section all of whose germs vanish is zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

section Fib

variable {X : Scheme.{u}}

/-- The underlying point of a fibre point. -/
def fpt (x : X) {W : X.Etale} (a : (geomPtAt x).point.fiber.obj W) : W.left :=
  fl x a (default : Spec (CommRingCat.of (geomPtAt x).Ω))

/-- Every point of an etale object carries a fibre point of the geometric point at its image. -/
theorem exists_fib_over (W : X.Etale) (w : W.left) :
    ∃ a : (geomPtAt (W.hom w)).point.fiber.obj W, fpt (W.hom w) a = w := by
  obtain ⟨t, ht⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective (geomPtAt (W.hom w)).pt
    (center_geomPtAt (W.hom w)) W ⟨w, rfl⟩
  exact ⟨t, congrArg Subtype.val ht⟩

/-- Lifting a fibre point along an etale arrow through a given point. -/
theorem exists_lift_fib {V T : X.Etale} (g : V ⟶ T) (x : X) (a : (geomPtAt x).point.fiber.obj T) (v : V.left)
    (hv : g.left v = fpt x a) :
    ∃ b : (geomPtAt x).point.fiber.obj V, (geomPtAt x).point.fiber.map g b = a ∧ fpt x b = v := by
  obtain ⟨l, hl, hl'⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (Ω := (geomPtAt x).Ω) g.left (fl x a) v hv
  have hw : l ≫ V.hom = (geomPtAt x).pt := by
    rw [← MorphismProperty.Over.w g, ← Category.assoc, hl]
    exact Over.w ((geomPtAt x).liftOf a)
  let b : (geomPtAt x).point.fiber.obj V :=
    (Over.homMk l hw : CategoryTheory.Over.mk (geomPtAt x).pt ⟶ (Scheme.Etale.forget X).obj V)
  exact ⟨b, fiber_ext _ hl, hl'⟩

theorem fib_left_map {V T : X.Etale} (g : V ⟶ T) (x : X) (b : (geomPtAt x).point.fiber.obj V) :
    fpt x ((geomPtAt x).point.fiber.map g b) = g.left (fpt x b) := rfl

theorem fib_over (x : X) {T : X.Etale} (a : (geomPtAt x).point.fiber.obj T) : T.hom (fpt x a) = x := by
  rw [fpt, ← Scheme.Hom.comp_apply, show fl x a ≫ T.hom = (geomPtAt x).pt from Over.w ((geomPtAt x).liftOf a)]
  exact center_geomPtAt x

end Fib

section Germ

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

theorem ux_π (x : Y) (T : Y.Etale) (a : (geomPtAt x).point.fiber.obj T) :
    (ux F x).hom.app (op T) ≫ Pi.π (fun _ => Mx F x) a = (geomPtAt x).point.toPresheafFiber T a F.obj :=
  ((geomPtAt x).point.skyscraperPresheafHomEquiv_app_π _ T a).trans (Category.comp_id _)

theorem ux_π_apply (x : Y) {T : Y.Etale} (a : (geomPtAt x).point.fiber.obj T) (s : F.obj.obj (op T)) :
    (Pi.π (fun _ => Mx F x) a).hom (((ux F x).hom.app (op T)).hom s) =
      ((geomPtAt x).point.toPresheafFiber T a F.obj).hom s := by
  exact congrArg (fun g => g.hom s) (ux_π F x T a)

theorem ux_eq_zero_iff (x : Y) {T : Y.Etale} (s : F.obj.obj (op T)) :
    ((ux F x).hom.app (op T)).hom s = 0 ↔
      ∀ a : (geomPtAt x).point.fiber.obj T, ((geomPtAt x).point.toPresheafFiber T a F.obj).hom s = 0 := by
  constructor
  · intro h a
    exact (ux_π_apply F x a s).symm.trans ((congrArg (Pi.π (fun _ => Mx F x) a).hom h).trans (map_zero _))
  · intro h
    exact pi_ext _ _ fun a => (ux_π_apply F x a s).trans ((h a).trans (map_zero _).symm)

end Germ

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_RepExt =====
section

/-!
# S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)

For `ρ : Representation Λ G M` and a 1-cocycle `c` (`IsCocycle ρ c`):
* `extRep ρ c hc` on `M × Λ`: `g • (m, a) = (ρ g m + a • c g, a)`; `M → M × Λ → Λ` is equivariant
  (`extRep_inl`, `extRep_snd`); `isOpen_ker_extRep`: open kernel if `ρ` has open kernel and `c` is locally constant;
* `exists_retraction_iff`: an equivariant retraction of `M → M × Λ` exists iff `c` is a coboundary;
* for an extension `0 → M →ⁱ E →ᵖ Λ → 0` of representations and `w ∈ E` with `p w = 1`: `extCocycle` is a cocycle
  (`isCocycle_extCocycle`), and `extIso : E ≃ₗ M × Λ` intertwines `ρE` with `extRep` (`extIso_equivariant`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCompact

section RepExt

end RepExt

section FromExt

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  {ρ : Representation Λ G M} {E : Type*} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ G E}
  {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}

variable (h : IsRepExt ρ ρE i p) (w : E) (hw : p w = 1)

theorem IsRepExt.i_pre (v : LinearMap.range i) : i (h.pre v) = v :=
  congrArg Subtype.val ((LinearEquiv.ofInjective i h.inj).apply_symm_apply v)

/-- **The cocycle of an extension**: `g ↦ i⁻¹(g w - w)`. -/
def extCocycle (g : G) : M := h.pre ⟨ρE g w - w, h.mem_range w g⟩

theorem i_extCocycle (g : G) : i (extCocycle h w g) = ρE g w - w := h.i_pre _

theorem isCocycle_extCocycle : IsCocycle ρ (extCocycle h w) := by
  intro g g'
  apply h.inj
  rw [map_add, i_extCocycle, i_extCocycle, ← LinearMap.comp_apply i (ρ g), h.equiv_i g, LinearMap.comp_apply,
    i_extCocycle, map_mul, map_sub]
  show ρE g (ρE g' w) - w = ρE g w - w + (ρE g (ρE g' w) - ρE g w)
  abel

/-- `v ↦ (i⁻¹(v - p v • w), p v)`. -/
def extIsoFun : E →ₗ[Λ] M × Λ where
  toFun v := (h.pre ⟨v - p v • w, by
    rw [h.exact, LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]⟩, p v)
  map_add' v v' := by
    refine Prod.ext (h.inj ?_) (map_add p v v')
    simp only [Prod.fst_add, map_add, h.i_pre]
    rw [add_smul]
    abel
  map_smul' a v := by
    refine Prod.ext (h.inj ?_) (by simp)
    simp only [Prod.smul_fst, map_smul, h.i_pre, RingHom.id_apply, smul_eq_mul, mul_smul, smul_sub]

theorem i_extIsoFun_fst (v : E) : i (extIsoFun h w hw v).1 = v - p v • w := h.i_pre _

theorem extIsoFun_snd (v : E) : (extIsoFun h w hw v).2 = p v := rfl

end FromExt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_LerayG =====
section

/-!
# S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)

Generic part (`LerayG`): `adj : L ⊣ R` between abelian categories, `L` preserving monomorphisms, `eAB : L A ≅ B`.
For `N : D` with injective presentation `N ↪ I ↠ Qt N`:
* `R1 R N := coker(R I → R (Qt N))` (`= R¹R N`), short exact `presA : 0 → R N → R I → C → 0` and
  `presB : 0 → C → R (Qt N) → R1 → 0`;
* `lift_push`: lifting `A`-sections along `R φ` from lifting `B`-sections along `φ`.
Under `hη : Ext²(B, -) = 0` and `hR : R1 R (Qt M) = 0` for all `M` (`R²R = 0`):
* **`H_push_Qt_eq_zero`**: `Ext^(m+1)(A, R (Qt M)) = 0`;
* **`H_push_eq_zero_of_R1`**: `Ext^(n+3)(A, R N) = 0` if `Ext^(n+1)(A, R1 R N) = 0`;
* **`H_push_two_eq_zero`**: `Ext²(A, R N) = 0` if every `A`-section of `R1 R N` lifts to `R (Qt N)`.
Specialised to `pull g ⊣ push g`, `A = Λ_X`, `B = Λ_Y` (étale cohomology `H Λ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- `R` of the projection `I → I/N`. -/
abbrev pushπ (R : D ⥤ C) (N : D) : R.obj (Injective.under N) ⟶ R.obj (Qt N) :=
  R.map (cokernel.π (Injective.ι N))

variable [R.PreservesZeroMorphisms]

variable [L.PreservesMonomorphisms]

variable {A : C} {B : D} (eAB : L.obj A ≅ B)

variable [HasExt.{w} C] [HasExt.{w} D]

/-- `Ext¹(B, I/M) = 0` when `Ext²(B, -) = 0`. -/
theorem H_Qt_one_eq_zero (hη : ∀ (M : D) (e : Ext.{w} B M 2), e = 0) (M : D) (e : Ext.{w} B (Qt M) 1) :
    e = 0 := by
  obtain ⟨x₂, rfl⟩ := Ext.covariant_sequence_exact₃ _ (injPres_shortExact M) e (show 1 + 1 = 2 from rfl)
    (hη _ _)
  rw [Ext.eq_zero_of_injective x₂, Ext.zero_comp]

end LerayG

open RamanujanPetersson.EtSheaves

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (Λ : Type u) [CommRing Λ]

/-- `Qt N = I/N` (étale sheaves). -/
abbrev Qt (N : EtSh Λ Y) : EtSh Λ Y := LerayG.Qt N

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_SuppFin =====
section

/-!
# S4-EtCompact: supports of sections of sheaves supported on closed points (O8c (B), file C6b)

* `isClosed_pt`: a point of an etale object over a closed point is closed; `finite_preimage_closed`: on a
  quasi-compact etale object only finitely many points lie over a closed point; `finite_fib` (trivial `Gal x`).
* `supp F s`: the points carrying a fibre point at which the germ of `s` is nonzero; `isClosed_supp`;
  `germ_eq_zero_of_not_mem_supp`.
* **`finite_supp`**: if the stalks of `F` vanish at non-closed points and `Y` is locally noetherian, every section
  over an affine etale object has finite support (`finite_of_isClosed_pts`: a closed set of closed points in a
  noetherian quasi-sober space is finite).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

section Top

end Top

section Supp

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- The support of a section. -/
def supp {T : Y.Etale} (s : F.obj.obj (op T)) : Set T.left :=
  {t | ∃ (y : Y) (a : (geomPtAt y).point.fiber.obj T), fpt y a = t ∧
    ((geomPtAt y).point.toPresheafFiber T a F.obj).hom s ≠ 0}

theorem germ_eq_zero_of_not_mem_supp {T : Y.Etale} (s : F.obj.obj (op T)) (y : Y)
    (a : (geomPtAt y).point.fiber.obj T) (h : fpt y a ∉ supp F s) :
    ((geomPtAt y).point.toPresheafFiber T a F.obj).hom s = 0 := by
  by_contra hne
  exact h ⟨y, a, rfl, hne⟩

theorem isClosed_supp {T : Y.Etale} (s : F.obj.obj (op T)) : IsClosed (supp F s) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro t ht
  obtain ⟨a, ha⟩ := exists_fib_over T t
  have h0 := germ_eq_zero_of_not_mem_supp F s _ a (by rw [ha]; exact ht)
  obtain ⟨V, g, b, hb, hs⟩ := exists_nbhd_of_germ_eq_zero F _ a s h0
  refine ⟨Set.range g.left, ?_, g.left.isOpenMap.isOpen_range, ⟨fpt _ b, ?_⟩⟩
  · rintro _ ⟨v, rfl⟩ ⟨y, a', ha', hne⟩
    obtain ⟨b', hb', -⟩ := exists_lift_fib g y a' v ha'.symm
    apply hne
    rw [← hb', ← germ_map, hs, map_zero]
  · exact (fib_left_map g _ b).symm.trans ((congrArg (fpt _) hb).trans ha)

/-- Points of the support lie over closed points when the stalks vanish at non-closed points. -/
theorem isClosed_of_mem_supp (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y)) {T : Y.Etale}
    (s : F.obj.obj (op T)) {t : T.left} (ht : t ∈ supp F s) : IsClosed ({T.hom t} : Set Y) := by
  obtain ⟨y, a, rfl, hne⟩ := ht
  rw [fib_over]
  by_contra h
  apply hne
  have := congrArg (fun φ => φ.hom s)
    ((hF y h).eq_of_tgt ((geomPtAt y).point.toPresheafFiber T a F.obj) 0)
  exact this

/-- **Finite support** over affine etale objects. -/
theorem finite_supp [IsLocallyNoetherian Y] (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y))
    {T : Y.Etale} [IsAffine T.left] (s : F.obj.obj (op T)) : (supp F s).Finite := by
  have : IsLocallyNoetherian ((Functor.fromPUnit Y).obj T.right) := ‹IsLocallyNoetherian Y›
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  have : IsNoetherian T.left := (isNoetherian_iff _).2 ⟨inferInstance, inferInstance⟩
  exact finite_of_isClosed_pts (isClosed_supp F s) fun t ht => isClosed_pt t (isClosed_of_mem_supp F hF s ht)

end Supp

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtArtinVan_ClDiv =====
section

/-!
# S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is

For a function field `F / K(x)` over an algebraically closed `K`:
* `count_spanSingleton`: the `v`-adic count of the principal fractional ideal `(f)` is `ord_v f`;
* `classGroup_pow_surj`: if every class of `Pic⁰(F / K)` is `d`-divisible, so is every class of
  `ClassGroup (Rfin K F)` (the class of `I` comes from `Σ count_v(I)·v − deg·∞` in `Pic⁰`);
* `pow_surj_of_mulEquiv`, `classGroup_pow_surj_of_ringEquiv`: divisibility moves along ring isomorphisms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace RamanujanPetersson.EtArtinVan.ClDiv

open RamanujanPetersson.Places (Rfin Rinf Place Divisor)
open RamanujanPetersson.JacComplete (PicK Pic0K clsK PrincK)

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- **Class-group divisibility from `Pic⁰` divisibility** (`K` algebraically closed). -/
theorem classGroup_pow_surj [IsAlgClosed K] {d : ℕ} (hd : ∀ x ∈ Pic0K K F, ∃ z, d • z = x)
    (c : ClassGroup (Rfin K F)) : ∃ c', c' ^ d = c := by
  classical
  refine ClassGroup.induction F (fun I => ?_) c
  have hI0 : (I : FractionalIdeal (Rfin K F)⁰ F) ≠ 0 := I.ne_zero
  let e : HeightOneSpectrum (Rfin K F) →₀ ℤ := Finsupp.ofSupportFinite
    (fun v => FractionalIdeal.count F v (I : FractionalIdeal (Rfin K F)⁰ F))
    (Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors (I : FractionalIdeal (Rfin K F)⁰ F)))
  obtain ⟨Q⟩ := PlacesK.nonempty_infPlace K F
  let D0 : Divisor K F := e.sumElim 0
  let D : Divisor K F := D0 - Finsupp.single (Sum.inr Q) D0.deg
  have hD : clsK K F D ∈ Pic0K K F := by
    rw [JacComplete.mem_Pic0K, JacComplete.degPicK_clsK, PlacesK.Divisor.deg_sub,
      JacComplete.deg_single', sub_self]
  obtain ⟨z, hz⟩ := hd _ hD
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h1 : clsK K F (d • E) = clsK K F D := by
    rw [← hz]; exact map_nsmul (QuotientAddGroup.mk' (PrincK K F)) d E
  obtain ⟨f, hf, hfD⟩ := (JacComplete.clsK_eq_iff K F).1 h1
  have hord : ∀ v : HeightOneSpectrum (Rfin K F), Places.ord v f =
      -((d : ℤ) * E (Sum.inl v)) + FractionalIdeal.count F v (I : FractionalIdeal (Rfin K F)⁰ F) := by
    intro v
    have h2 := congrArg (fun D' : Divisor K F => D' (Sum.inl v)) hfD
    simp only [PlacesK.div_apply, Places.Place.ord_inl, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
      Pi.neg_apply, Finsupp.smul_apply, nsmul_eq_mul, D, D0, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.sumElim_inl, Finsupp.single_apply, reduceCtorEq, if_false, sub_zero] at h2
    rw [h2]; rfl
  let eF : HeightOneSpectrum (Rfin K F) →₀ ℤ :=
    Finsupp.comapDomain Sum.inl E Sum.inl_injective.injOn
  let J : FractionalIdeal (Rfin K F)⁰ F := eF.prod (fun v n => (v.asIdeal : FractionalIdeal (Rfin K F)⁰ F) ^ n)
  have hJ0 : J ≠ 0 := Finsupp.prod_ne_zero_iff.2 fun v _ =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)
  have hcJ : ∀ v, FractionalIdeal.count F v J = E (Sum.inl v) := fun v => by
    rw [FractionalIdeal.count_finsuppProd]; rfl
  have hf0 : FractionalIdeal.spanSingleton (Rfin K F)⁰ f ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.2 hf
  have hEq : (I : FractionalIdeal (Rfin K F)⁰ F) = FractionalIdeal.spanSingleton (Rfin K F)⁰ f * J ^ d := by
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hI0,
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F (mul_ne_zero hf0 (pow_ne_zero d hJ0))]
    refine finprod_congr fun v => ?_
    congr 1
    rw [FractionalIdeal.count_mul F v hf0 (pow_ne_zero d hJ0), FractionalIdeal.count_pow, hcJ,
      count_spanSingleton v hf, hord]
    ring
  refine ⟨ClassGroup.mk F (Units.mk0 J hJ0), ?_⟩
  have hU : I = Units.mk0 _ hf0 * (Units.mk0 J hJ0) ^ d := Units.ext (by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, hEq])
  have hP : ClassGroup.mk F (Units.mk0 _ hf0) = 1 := by
    rw [ClassGroup.mk_eq_one_iff, Units.val_mk0, FractionalIdeal.coe_spanSingleton]
    exact ⟨⟨f, rfl⟩⟩
  rw [hU, map_mul, map_pow, hP, one_mul]

end RamanujanPetersson.EtArtinVan.ClDiv


end

-- ===== S4.Def_RP_EtArtinVan_KumCl =====
section

/-!
# S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group

`A` a Dedekind domain whose class group is `d`-divisible.

* `exists_mem_mul_eq`: for `E ≠ 0` and a prime `y`, some `t ∈ E` has `(t) = E G` with `G ⊄ y`;
* **`kumUnif_of_classGroup`**: `KumUnif A d`. For `x ≠ 0` take `F ⊄ x` with `x F^d = (π)`
  (`[F] = [x]^(-1/d)` moved off `x` by the lemma above); at `y ≠ x`, `(t) = F G` with `G ⊄ y` and `s₁ ∈ x \ y`
  give `π g = s₁ t^d` with `g ∉ y` (cancel `F^d` in `x F^d (g) = (s₁) F^d G^d`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open nonZeroDivisors

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- **`KumUnif` from a `d`-divisible class group.** -/
theorem kumUnif_of_classGroup {d : ℕ} (hdiv : ∀ c : ClassGroup A, ∃ c', c' ^ d = c) : KumUnif A d := by
  intro x hx0
  have hxm : x.asIdeal.IsMaximal := x.isPrime.isMaximal hx0
  have hx0' : x.asIdeal ∈ (Ideal A)⁰ := mem_nonZeroDivisors_of_ne_zero hx0
  obtain ⟨c', hc'⟩ := hdiv (ClassGroup.mk0 ⟨x.asIdeal, hx0'⟩)⁻¹
  obtain ⟨⟨E, hE⟩, hEc⟩ := ClassGroup.mk0_surjective c'⁻¹
  obtain ⟨e, -, F, hF, hFx⟩ := exists_mem_mul_eq E (nonZeroDivisors.ne_zero hE) x.asIdeal
  have hF0 : F ≠ ⊥ := fun h => hFx (h ▸ bot_le)
  have hF0' : F ∈ (Ideal A)⁰ := mem_nonZeroDivisors_of_ne_zero hF0
  -- the class of `F` is `c'`
  have he0 : Ideal.span {e} ∈ (Ideal A)⁰ := by
    rw [hF]; exact Submonoid.mul_mem _ hE hF0'
  have h1 : ClassGroup.mk0 ⟨Ideal.span {e}, he0⟩ = 1 := (ClassGroup.mk0_eq_one_iff he0).2 ⟨⟨e, rfl⟩⟩
  have hmul : (⟨Ideal.span {e}, he0⟩ : (Ideal A)⁰) = ⟨E, hE⟩ * ⟨F, hF0'⟩ := Subtype.ext hF
  rw [hmul, map_mul, hEc] at h1
  have hFc : ClassGroup.mk0 ⟨F, hF0'⟩ = c' := by
    rw [← inv_mul_cancel_left c'⁻¹ (ClassGroup.mk0 ⟨F, hF0'⟩), h1, inv_inv, mul_one]
  -- `x F^d = (π)`
  have hxF : x.asIdeal * F ^ d ∈ (Ideal A)⁰ := Submonoid.mul_mem _ hx0' (Submonoid.pow_mem _ hF0' d)
  have hxFc : ClassGroup.mk0 ⟨x.asIdeal * F ^ d, hxF⟩ = 1 := by
    have : (⟨x.asIdeal * F ^ d, hxF⟩ : (Ideal A)⁰) = ⟨x.asIdeal, hx0'⟩ * ⟨F, hF0'⟩ ^ d := Subtype.ext (by simp)
    rw [this, map_mul, map_pow, hFc, hc', mul_inv_cancel]
  have hP := (ClassGroup.mk0_eq_one_iff hxF).1 hxFc
  set π := Submodule.IsPrincipal.generator (x.asIdeal * F ^ d) with hπdef
  have hπ : x.asIdeal * F ^ d = Ideal.span {π} := (Submodule.IsPrincipal.span_singleton_generator _).symm
  have hπ0 : π ≠ 0 := by
    rintro h0
    rw [h0, Ideal.span_singleton_eq_bot.2 rfl] at hπ
    exact nonZeroDivisors.ne_zero hxF hπ
  have hFd : ¬ F ^ d ≤ x.asIdeal := fun h => hFx (Ideal.IsPrime.le_of_pow_le h)
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · have : π ∈ Ideal.span {π} := Ideal.subset_span rfl
    rw [← hπ] at this
    exact (Ideal.mul_le_inf.trans inf_le_left) this
  · obtain ⟨s, hsF, hsx⟩ := SetLike.not_le_iff_exists.1 hFd
    refine ⟨s, hsx, fun a ha => ?_⟩
    rw [← hπ, mul_comm s a]
    exact Ideal.mul_mem_mul ha hsF
  · intro y hyx
    have hxy : ¬ x.asIdeal ≤ y.asIdeal := fun h =>
      hyx (PrimeSpectrum.ext (hxm.eq_of_le y.isPrime.ne_top h).symm)
    obtain ⟨s₁, hs₁x, hs₁y⟩ := SetLike.not_le_iff_exists.1 hxy
    obtain ⟨t, htF, G, hG, hGy⟩ := exists_mem_mul_eq F hF0 y.asIdeal
    have hmem : s₁ * t ^ d ∈ Ideal.span {π} := by
      rw [← hπ]
      exact Ideal.mul_mem_mul hs₁x (Ideal.pow_mem_pow htF d)
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨g, s₁, t, 1, fun hgy => ?_, hs₁y, by rw [pow_one, mul_comm, hg]⟩
    -- `x F^d (g) = (s₁) F^d G^d`, cancel `F^d`
    have hid : F ^ d * (x.asIdeal * Ideal.span {g}) = F ^ d * (Ideal.span {s₁} * G ^ d) := by
      calc F ^ d * (x.asIdeal * Ideal.span {g}) = (x.asIdeal * F ^ d) * Ideal.span {g} := by ring
        _ = Ideal.span {s₁} * (Ideal.span {t}) ^ d := by
          rw [hπ, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow,
            Ideal.span_singleton_mul_span_singleton, mul_comm π g, hg]
        _ = F ^ d * (Ideal.span {s₁} * G ^ d) := by rw [hG, mul_pow]; ring
    have hcan := mul_left_cancel₀ (pow_ne_zero d hF0) hid
    have hGd : ¬ G ^ d ≤ y.asIdeal := fun h => hGy (Ideal.IsPrime.le_of_pow_le h)
    obtain ⟨g₂, hg₂G, hg₂y⟩ := SetLike.not_le_iff_exists.1 hGd
    have hin : s₁ * g₂ ∈ x.asIdeal * Ideal.span {g} := by
      rw [hcan]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hg₂G
    have hle : x.asIdeal * Ideal.span {g} ≤ y.asIdeal :=
      (Ideal.mul_le_inf.trans inf_le_right).trans ((Ideal.span_singleton_le_iff_mem _).2 hgy)
    exact (y.isPrime.mem_or_mem (hle hin)).elim hs₁y hg₂y

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc2 =====
section

/-!
# S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group

For `E ⊆ k` and `α ∈ Ω = (k(X))^alg` (scoped instances `E(X) → Ω` by `ratE`, `E[X] → Ω`):
* `Fun E α := E(X)⟮α⟯ ⊆ Ω`, with the function-field package over `E` (towers `towerFunPR`, `towerFunEP`);
* `classGroup_fbar`: for `KF` the constant field of `Fun E α` and `l ≠ char`, every class of
  `ClassGroup (Rfin k̄ (Fun · k̄))` (inside `Ω`) is an `l`-th power (`pic0K_divisible` + `ClDiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

scoped instance towerFunEP (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) :
    IsScalarTower E E[X] (Fun E α) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    change algebraMap E (AlgebraicClosure (RatFunc k)) c =
      ratE E (algebraMap E[X] (RatFunc E) (algebraMap E E[X] c))
    rw [← IsScalarTower.algebraMap_apply E E[X] (RatFunc E), (ratE E).commutes]

theorem isSeparable_Fun (E : IntermediateField Fp k) {α : AlgebraicClosure (RatFunc k)}
    (hα : IsSeparable (RatFunc E) α) : Algebra.IsSeparable (RatFunc E) (Fun E α) :=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc E) _).2 hα

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc3 =====
section

/-!
# S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`

* generic: `isIntegral_of_pow_eq_self`, `exists_pow_eq_self`, `exists_algebraMap_eq_of_isIntegral`,
  `integralClosureEquiv` (integral closures along compatible ring isomorphisms);
* `kbar_eq_range`: `k̄ = alg. closure of KF in Ω` is the image of `k`; `sigmaK : k ≃+* k̄`;
* `mem_Fbar_iff`: `F̄ = Fun · k̄` and `L` have the same elements of `Ω`;
* the final `classGroup_div` is in `Desc4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Fixed

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

theorem algebraMap_mem_kbar (c : k) :
    algebraMap k (AlgebraicClosure (RatFunc k)) c ∈
      JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)) := by
  obtain ⟨N, hN, h⟩ := exists_pow_eq_self_k Fp c
  exact isIntegral_of_pow_eq_self hN (by rw [← map_pow, h])

end Fixed

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtPBC_A_FinGenA =====
section

/-!
# S4-EtPBC-A, M4(A): finitely many generating sections over AFFINE etale `P`-schemes

* **`exists_affine_le`**: every etale neighbourhood of a geometric point is refined by one with affine total space;
* `exists_repG_aff`, `exists_pullRepG_aff`, `exists_fg_aff`: the representations of `FinGen` over affines;
* **`bcSurj_of_fg_aff`**: `BCSurj 0` for `G` from `BCSurj 0` for the subsheaves `ker (coker φ)` generated by finitely
  many sections `φ : ∐ Λ[W x] ⟶ G` with every `(W x).left` affine.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite GrothendieckTopology Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech
  RamanujanPetersson.EtCompact.Supp

universe u

/-- **Every etale neighbourhood is refined by an affine one.** -/
theorem exists_affine_le {T : Scheme.{u}} (t : GeomPt T) (j : Nbhd t) :
    ∃ (j' : Nbhd t) (_ : j' ⟶ j), IsAffine j'.1.left := by
  obtain ⟨p0⟩ : Nonempty (Spec (CommRingCat.of t.Ω)) := ⟨default⟩
  have hsub : ∀ p : Spec (CommRingCat.of t.Ω), p = p0 := fun p =>
    Subsingleton.elim (α := PrimeSpectrum t.Ω) _ _
  obtain ⟨R, f, hf, ⟨y, hy⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (X := j.1.left)
    (x := nbv t j p0) (U := ⊤) (by simp)
  have : IsOpenImmersion f := hf
  have hR : Set.range (nbv t j) ⊆ Set.range f := by
    rintro _ ⟨p, rfl⟩
    exact ⟨y, by rw [hsub p]; exact hy⟩
  let v : Spec (CommRingCat.of t.Ω) ⟶ Spec R := IsOpenImmersion.lift f (nbv t j) hR
  have hv : v ≫ f = nbv t j := IsOpenImmersion.lift_fac f (nbv t j) hR
  let E : T.Etale := MorphismProperty.Over.mk ⊤ (f ≫ nbh t j) (by
    have : Etale (nbh t j) := j.1.prop
    infer_instance)
  have hvE : v ≫ (f ≫ nbh t j) = t.pt := by rw [← Category.assoc, hv, nbv_w]
  let j' : Nbhd t := t.point.fiber.elementsMk E (Over.homMk v hvE :
    CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget T).obj E)
  let a : E ⟶ j.1 := MorphismProperty.Over.homMk f rfl trivial
  refine ⟨j', ⟨a, fiber_ext t ((liftOf_map_left' t a j'.2).trans hv)⟩, ?_⟩
  show IsAffine (Spec R)
  infer_instance

section Gen

end Gen

section Red

end Red

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_A_EFin =====
section

/-!
# S4-EtPBC-A, M4(E), EFin: geometric fibres of quasi-compact etale objects are finite

For `W : P.Etale` with `W.hom` quasi-compact and any `x : P`, the fibre of `geomPtAt x` over `W` is finite
(**`finite_fiber`**): a fibre point gives a `κ(x)`-algebra map from the global sections of the scheme-theoretic fibre
`W ×_P Spec κ(x)` (finite over `κ(x)`: etale and quasi-compact) to `Ω`, injectively.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC.GenGeo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.Cech

universe u

variable {P : Scheme.{u}}

/-- **Geometric fibres of quasi-compact etale objects are finite.** -/
theorem finite_fiber (W : P.Etale) [QuasiCompact W.hom] (x : P) :
    Finite ((geomPtAt x).point.fiber.obj W) := by
  have hq0 : IsFinite (W.hom.fiberToSpecResidueField x) := inferInstance
  have hq : IsFinite (pullback.snd W.hom (P.fromSpecResidueField x)) := hq0
  have hA : IsAffine (pullback W.hom (P.fromSpecResidueField x)) :=
    isAffine_of_isAffineHom (pullback.snd W.hom (P.fromSpecResidueField x))
  let q := pullback.snd W.hom (P.fromSpecResidueField x)
  let κ := P.residueField x
  let Ω := SeparableClosure (P.residueField x)
  let B := Γ(pullback W.hom (P.fromSpecResidueField x), ⊤)
  let algK : κ ⟶ B := (Scheme.ΓSpecIso κ).inv ≫ q.appTop
  let alg : κ ⟶ CommRingCat.of Ω := CommRingCat.ofHom (algebraMap (P.residueField x) (SeparableClosure (P.residueField x)))
  let b : (geomPtAt x).point.fiber.obj W → (Spec (CommRingCat.of Ω) ⟶ pullback W.hom (P.fromSpecResidueField x)) :=
    fun a => pullback.lift (fl x a) (Spec.map alg) (by exact Over.w ((geomPtAt x).liftOf a))
  let ψ : (geomPtAt x).point.fiber.obj W → (B ⟶ CommRingCat.of Ω) :=
    fun a => (b a).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom
  have hψ : ∀ a, algK ≫ ψ a = alg := by
    intro a
    have e1 : b a ≫ q = Spec.map alg := pullback.lift_snd _ _ _
    have e2 : q.appTop ≫ (b a).appTop = (Spec.map alg).appTop := by
      rw [← Scheme.Hom.comp_appTop, e1]
    change (Scheme.ΓSpecIso κ).inv ≫ q.appTop ≫ (b a).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom = alg
    rw [← Category.assoc q.appTop, e2, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hinj : Function.Injective ψ := by
    intro a a' h
    have h1 : (b a).appTop = (b a').appTop := by
      have := congrArg (· ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv) h
      simpa [ψ] using this
    have h2 : b a = b a' := ext_of_isAffine h1
    have e : ∀ c, b c ≫ pullback.fst W.hom (P.fromSpecResidueField x) = fl x c :=
      fun c => pullback.lift_fst _ _ _
    have h3 : fl x a = fl x a' :=
      (e a).symm.trans ((congrArg (· ≫ pullback.fst W.hom (P.fromSpecResidueField x)) h2).trans (e a'))
    exact fiber_ext _ h3
  let _ : Algebra κ B := algK.hom.toAlgebra
  have hfin : Module.Finite κ B := by
    have h1 : q.appTop.hom.Finite := q.finite_appTop
    have h2 : ((Scheme.ΓSpecIso κ).inv).hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso κ).inv).2
    have h3 : algK.hom.Finite := by
      change (q.appTop.hom.comp (Scheme.ΓSpecIso κ).inv.hom).Finite
      exact h1.comp h2
    exact h3
  let ψA : (geomPtAt x).point.fiber.obj W → (B →ₐ[κ] Ω) := fun a =>
    { toRingHom := (ψ a).hom
      commutes' := fun c => by
        have := congrArg (fun f => f.hom c) (hψ a)
        exact this }
  have hinjA : Function.Injective ψA := by
    intro a a' h
    refine hinj ?_
    apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom h
  exact Finite.of_injective ψA hinjA

end RamanujanPetersson.EtPBC.GenGeo

end

end

-- ===== S4.Def_RP_EtPBC_A_EGeoB =====
section

/-!
# S4-EtPBC-A, M4(E), EGeoB: a splitting neighbourhood of a geometric point and its sections

* `exists_common_nbhd`: finitely many etale neighbourhoods of `t` have a common affine refinement;
* `FibPts x W := Σ j, fibre of W j over x̄`, finite (`finite_fibPts`); **`exists_split`**: an affine `T` with a point
  `t` over `x̄` and maps `τ p : T ⟶ W p.1` sending `t` to `p.2`, for all `p : FibPts x W`;
* `exists_opens_unique`, `specializes_of_unique`: shrinking `T` so that `fpt t` is its only point over `x`; then every
  point of `T` over a specialisation of `x` is a specialisation of `fpt t`;
* `prd W T` (`W ×_P T`), `prW`, `prT`, `sec τ` (the section of `prT` given by `τ : T ⟶ W`), `pair a t`;
* **`exists_eq_tau`**: if every point of `W` over `x̄` is `τ b (t)` and `fpt t ⤳ fpt t'` (`t'` over `ȳ`), every point
  `a` of `W` over `ȳ` is `τ b (t')` for some `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC.GenGeo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech

universe u

variable {P : Scheme.{u}}

/-- **Finitely many etale neighbourhoods have a common affine refinement.** -/
theorem exists_common_nbhd (t : GeomPt P) {K : Type u} [Finite K] (j : K → Nbhd t) :
    ∃ (j' : Nbhd t) (_ : ∀ k, j' ⟶ j k), IsAffine j'.1.left := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  have h : ∀ k, Nonempty (S ⟶ j k) := fun k => hS (Finset.mem_image_of_mem j (Finset.mem_univ k))
  obtain ⟨j', a, hj'⟩ := exists_affine_le t S
  exact ⟨j', fun k => a ≫ (h k).some, hj'⟩

theorem finite_fibPts (x : P) {J : Type u} [Finite J] (W : J → P.Etale) [∀ j, QuasiCompact (W j).hom] :
    Finite (FibPts x W) := by
  have : ∀ j, Finite ((geomPtAt x).point.fiber.obj (W j)) := fun j => finite_fiber (W j) x
  infer_instance

section Prd

end Prd

end RamanujanPetersson.EtPBC.GenGeo

end

end

-- ===== S4.Def_RP_EtPBC_A_O2MVo =====
section

/-!
# S4-EtPBC-A, O2 (MV route), MVo: Mayer-Vietoris for an open `U ⊆ P` and `W : P.Etale`

* `toTop W : W ⟶ etId P`, `toTop_ext`; the fibre of `etId P` is a singleton (`topPt`, `fpt_topPt`);
* `opEt U := opn (etId P) U`: its fibre over `x̄` is subsingleton, nonempty iff `x ∈ U` (`opPt`, `mem_of_fib_opEt`);
* `prd_fib_ext`; `prW_bijective` (`x ∈ U`), `prT_bijective` (`x ∉ U`) for `prd W (opEt U)`;
* **`mvOpen_shortExact`**: `0 → Λ[W ×_P U] → Λ[W] ⊞ Λ[U] → Λ[P] → 0` is short exact when every `x ∉ U` has exactly
  one fibre point of `W` over `x̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.EtMV

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech
  RamanujanPetersson.EtPBC.GenGeo

universe u

variable {P : Scheme.{u}}

instance subsingleton_fib_top (x : P) : Subsingleton ((geomPtAt x).point.fiber.obj (etId P)) := by
  have h : ∀ c : (geomPtAt x).point.fiber.obj (etId P), ((geomPtAt x).liftOf c).left = (geomPtAt x).pt :=
    fun c => (Category.comp_id _).symm.trans (Over.w ((geomPtAt x).liftOf c))
  exact ⟨fun a b => fiber_ext _ ((h a).trans (h b).symm)⟩

end RamanujanPetersson.EtPBC.EtMV

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Tr1 =====
section

/-!
# S4-EtPBC-A, O2 M6b (O2Tr1): the trace section of a separated etale `W` of constant degree over an open

* `agr τ₁ τ₂`: for `τ₁ τ₂ : T ⟶ W` over `P` (`W` separated etale), the range of the pull-back of the diagonal of `W`
  along `(τ₁, τ₂)`: closed (`isClosed_agr`), and a fibre point `v` of `T` has `τ₁ v = τ₂ v` iff `fpt v ∈ agr τ₁ τ₂`
  (`mem_agr_iff`).
* **`exists_split_inj`**: for `x ∈ U₀` and `W` quasi-compact separated etale, an etale `T` over `U₀` with a point `t`
  over `x̄` and maps `τ p : T ⟶ W` (`p` in the fibre of `W` over `x̄`) with `τ p (t) = p`, pairwise distinct at every
  geometric point of `T`.
* `locSec τ = Σ_p τ_p^* taut`; `stalkFree_locSec_apply` (all coefficients of its germ are `1` where the `τ_p` biject
  onto the fibre); `stalkFree_injective`.
* **`exists_tr`**: if every geometric fibre of `W` over `U₀` has `n` points, there is a section `s ∈ Λ[W](U₀)` whose
  germ at every geometric point of `U₀` is the sum of all points of the fibre (the trace `Λ[U₀] ⟶ Λ[W]`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC.EtTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.GenGeo RamanujanPetersson.EtPBC.EtMV

universe u

variable {P : Scheme.{u}}

section Agr

variable {T W : P.Etale} (τ₁ τ₂ : T ⟶ W)

/-- **Fibre points agree iff the underlying point lies in the agreement locus.** -/
theorem mem_agr_iff (y : P) (v : (geomPtAt y).point.fiber.obj T) :
    fpt y v ∈ agr τ₁ τ₂ ↔ (geomPtAt y).point.fiber.map τ₁ v = (geomPtAt y).point.fiber.map τ₂ v := by
  constructor
  · intro h
    refine fiber_ext _ ?_
    show fl y v ≫ τ₁.left = fl y v ≫ τ₂.left
    refine comp_eq_of_range_sub τ₁ τ₂ (fl y v) ?_
    rintro _ ⟨s, rfl⟩
    rwa [Subsingleton.elim s default]
  · intro h
    have h1 : fl y v ≫ τ₁.left = fl y v ≫ τ₂.left := congrArg (fun c => ((geomPtAt y).liftOf c).left) h
    exact mem_agr_of_comp_eq τ₁ τ₂ (fl y v) h1 default

end Agr

section Loc

end Loc

end RamanujanPetersson.EtPBC.EtTr

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Sh1 =====
section

/-!
# S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree

* `shObj s`, `shι s`: a map `s : N ⟶ W` of etale `P`-schemes gives a sheet `N ⟶ N ×_P W` over `W`.
* `sheet_cover`: sheets that biject onto every geometric fibre cover `N ×_P W`; `sheet_sep`: distinct sheets
  do not meet; `shι_cancel`.
* **`push_epi`**: if `W` is quasi-compact separated etale over `P` with `n` points in every geometric fibre, then
  `push W.hom` preserves epimorphisms (stalk lifts on a splitting neighbourhood, glued over the sheets), and
  **`push_preservesFiniteColimits_of_deg`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC.EtShap

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.GenGeo RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.EtTr

universe u

variable {P : Scheme.{u}}

section Sheet

variable {W N : P.Etale}

/-- Two maps into the sheets agree on `N` and on `W`. -/
theorem lift_eq {S : Scheme.{u}} {s s' : N ⟶ W} (a b : S ⟶ N.left)
    (hab : a ≫ pullback.lift (𝟙 N.left) s.left (sh_lift_w s) =
      b ≫ pullback.lift (𝟙 N.left) s'.left (sh_lift_w s')) :
    a = b ∧ a ≫ s.left = b ≫ s'.left := by
  have h1 := congrArg (· ≫ pullback.fst N.hom W.hom) hab
  have h2 := congrArg (· ≫ pullback.snd N.hom W.hom) hab
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id] at h1 h2
  exact ⟨h1, h2⟩

theorem shι_cancel (s : N ⟶ W) {Z : W.left.Etale} (g g' : Z ⟶ shObj s) (h : g ≫ shι s = g' ≫ shι s) :
    g = g' :=
  MorphismProperty.Over.Hom.ext (lift_eq (s := s) (s' := s) g.left g'.left (congrArg (fun φ => φ.left) h)).1

/-- **Distinct sheets do not meet.** -/
theorem sheet_sep {ι : Type*} (σ : ι → (N ⟶ W))
    (hsep : ∀ (S : Scheme.{u}) (g : S ⟶ N.left) (p q : ι), g ≫ (σ p).left = g ≫ (σ q).left → ∀ _ : S, p = q)
    {p q : ι} {Z : W.left.Etale} (gi : Z ⟶ shObj (σ p)) (gj : Z ⟶ shObj (σ q))
    (h : gi ≫ shι (σ p) = gj ≫ shι (σ q)) (z : Z.left) : p = q := by
  have hl := lift_eq (s := σ p) (s' := σ q) gi.left gj.left (congrArg (fun φ => φ.left) h)
  exact hsep Z.left gi.left p q (hl.2.trans (congrArg (· ≫ (σ q).left) hl.1.symm)) z

/-- Sheets `c ≫ e ≫ τ p` through sheets `τ p` that are pairwise distinct at every geometric point. -/
theorem sep_of {T L M₀ : P.Etale} {ι : Type*} (τ : ι → (T ⟶ W))
    (hinj : ∀ (y : P) (v : (geomPtAt y).point.fiber.obj T) (p q : ι),
      (geomPtAt y).point.fiber.map (τ p) v = (geomPtAt y).point.fiber.map (τ q) v → p = q)
    (c : L ⟶ M₀) (e : M₀ ⟶ T) (S : Scheme.{u}) (g : S ⟶ L.left) (p q : ι)
    (hg : g ≫ (c ≫ e ≫ τ p).left = g ≫ (c ≫ e ≫ τ q).left) (s : S) : p = q := by
  have h3 : (g ≫ c.left ≫ e.left) ≫ (τ p).left = (g ≫ c.left ≫ e.left) ≫ (τ q).left := by
    simp only [Category.assoc]
    exact hg
  have hm := mem_agr_of_comp_eq (τ p) (τ q) _ h3 s
  obtain ⟨v, hv⟩ := exists_fib_over T ((g ≫ c.left ≫ e.left) s)
  rw [← hv] at hm
  exact hinj _ v p q ((mem_agr_iff (τ p) (τ q) _ v).1 hm)

end Sheet

section Lift

end Lift

end RamanujanPetersson.EtPBC.EtShap

end

end


