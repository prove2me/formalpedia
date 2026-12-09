-- Prove2me | Definitions.hex_7b.hex_32.Def_RPLib_FX_EtArtinVan_004
-- name    : RPLib_FX_EtArtinVan_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:18:37.784219+00:00
-- url     : https://prove2.me/theorems/7b32856d-6e8a-519d-8f3f-e82066821c26
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 004
-- statement:
--   File 004 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Stalk`: S4-EtSheaves, part 1: etale sheaves of `Λ`-modules, geometric points and stalks
--   * `S4.Def_RP_EtSheaves_Pull`: S4-EtSheaves, part 2: base change of the small etale site and pullback of etale sheaves
--   * `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
--   * `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
--   * `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
--   * `S4.Def_RP_EtSheaves_StalkRes`: S4-EtSheaves, part 38: stalks of a restriction, on germs
--   * `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
--   * `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
--   * `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
--   * `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
--   * `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
--   * `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
--   * `S4.Def_RP_EtCompact_Pt`: S4-EtCompact, part 14: cohomology of a separably closed point (O6d / O7 in dimension 0)
--   * `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
--   * `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
--   * `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_Twist`: S4-EtCompact, part 45: every Galois character is an obstruction (P2 of curve core v4)
--   * `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
--   * `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
--   * `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
--   * `S4.Def_RP_EtCompact_CechAff`: S4-EtCompact: the Cech nerve of an arrow between affine etale objects is affine (O8c (B), file C3)
--   * `S4.Def_RP_EtCompact_Cop`: S4-EtCompact: finite coproducts of affine etale objects (O8c (B), file C4)
--   * `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
--   * `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
--   * `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
--   * `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
--   * `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
--   * `S4.Def_RP_EtCompact_SuppFin`: S4-EtCompact: supports of sections of sheaves supported on closed points (O8c (B), file C6b)
--   * `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
--   * `S4.Def_RP_EtCompact_GPtIso`: S4-EtCompact, B1d: isomorphic geometric points, and the generic point through `g`
--   * `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
--   * `S4.Def_RP_EtPBC_A_BCMap`: S4-EtPBC-A, L1d: the data of the base change map at a geometric point
--   * `S4.Def_RP_EtPBC_A_Inj0e`: S4-EtPBC-A, G1d part 2: the shrunken neighbourhood `goodNbhd` and `goodHom` (`res0_eq_zero` is in `Inj0d1`)
--   * `S4.Def_RP_EtPBC_A_NbExt2`: S4-EtPBC-A, M2 F8a: extending a clopen of `Y_s` to an etale neighbourhood
--   * `S4.Def_RP_EtPBC_A_EGeoB`: S4-EtPBC-A, M4(E), EGeoB: a splitting neighbourhood of a geometric point and its sections
--   * `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_4d.hex_be.Def_RPLib_FX_EtArtinVan_001

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 004

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Stalk`: S4-EtSheaves, part 1: etale sheaves of `Λ`-modules, geometric points and stalks
* `S4.Def_RP_EtSheaves_Pull`: S4-EtSheaves, part 2: base change of the small etale site and pullback of etale sheaves
* `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
* `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
* `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
* `S4.Def_RP_EtSheaves_StalkRes`: S4-EtSheaves, part 38: stalks of a restriction, on germs
* `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
* `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
* `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
* `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
* `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
* `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
* `S4.Def_RP_EtCompact_Pt`: S4-EtCompact, part 14: cohomology of a separably closed point (O6d / O7 in dimension 0)
* `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
* `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
* `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_Twist`: S4-EtCompact, part 45: every Galois character is an obstruction (P2 of curve core v4)
* `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
* `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
* `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
* `S4.Def_RP_EtCompact_CechAff`: S4-EtCompact: the Cech nerve of an arrow between affine etale objects is affine (O8c (B), file C3)
* `S4.Def_RP_EtCompact_Cop`: S4-EtCompact: finite coproducts of affine etale objects (O8c (B), file C4)
* `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
* `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
* `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
* `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
* `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
* `S4.Def_RP_EtCompact_SuppFin`: S4-EtCompact: supports of sections of sheaves supported on closed points (O8c (B), file C6b)
* `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
* `S4.Def_RP_EtCompact_GPtIso`: S4-EtCompact, B1d: isomorphic geometric points, and the generic point through `g`
* `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
* `S4.Def_RP_EtPBC_A_BCMap`: S4-EtPBC-A, L1d: the data of the base change map at a geometric point
* `S4.Def_RP_EtPBC_A_Inj0e`: S4-EtPBC-A, G1d part 2: the shrunken neighbourhood `goodNbhd` and `goodHom` (`res0_eq_zero` is in `Inj0d1`)
* `S4.Def_RP_EtPBC_A_NbExt2`: S4-EtPBC-A, M2 F8a: extending a clopen of `Y_s` to an etale neighbourhood
* `S4.Def_RP_EtPBC_A_EGeoB`: S4-EtPBC-A, M4(E), EGeoB: a splitting neighbourhood of a geometric point and its sections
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

variable {X : Scheme.{u}} (s : GeomPt X)

/-- The point of `X` under the geometric point. -/
def center : X := s.pt default

/-- The point of the small etale site defined by `s`. -/
def point : (Scheme.smallEtaleTopology X).Point := Scheme.pointSmallEtale s.pt

variable (Λ : Type u) [CommRing Λ]

/-- The stalk functor `F ↦ F_s`. -/
def stalkF : EtSh Λ X ⥤ ModuleCat.{u} Λ := s.point.sheafFiber

instance : PreservesFiniteLimits (s.stalkF Λ) := by
  dsimp [stalkF]; infer_instance

instance : (s.stalkF Λ).IsLeftAdjoint := by
  dsimp [stalkF]; infer_instance

instance : PreservesColimits (s.stalkF Λ) := by
  dsimp [stalkF]; infer_instance

instance : PreservesFiniteColimits (s.stalkF Λ) := by
  dsimp [stalkF]; infer_instance

instance : (s.stalkF Λ).PreservesZeroMorphisms := by
  dsimp [stalkF]; infer_instance

end GeomPt

/-- The geometric point over `x` given by a separable closure of the residue field `κ(x)`. -/
def geomPtAt {X : Scheme.{u}} (x : X) : GeomPt X where
  Ω := SeparableClosure (X.residueField x)
  pt := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).2
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩

theorem center_geomPtAt {X : Scheme.{u}} (x : X) : (geomPtAt x).center = x := by
  simp only [GeomPt.center, geomPtAt, Scheme.SpecToEquivOfField]
  exact Scheme.fromSpecResidueField_apply x _

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- The stalk `F_x̄` at the geometric point `geomPtAt x`. -/
abbrev stalk (F : EtSh Λ X) (x : X) : ModuleCat.{u} Λ := ((geomPtAt x).stalkF Λ).obj F

/-- The points `geomPtAt x` form a conservative family. -/
theorem conservative (X : Scheme.{u}) :
    (ObjectProperty.ofObj (fun x : X => (geomPtAt x).point)).IsConservativeFamilyOfPoints :=
  Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Pull =====
section

/-!
# S4-EtSheaves, part 2: base change of the small etale site and pullback of etale sheaves

For `f : X ⟶ Y`, `etPull f : Y.Etale ⥤ X.Etale` sends `V → Y` to `V ×_Y X → X`. It preserves finite
limits (hence is representably flat) and preserves covers, so it is continuous for the small etale
topologies. The pushforward `push f` has a left adjoint `pull f` (`f^*`): Kan extension along the
essentially small affine etale site of `Y`. The stalk of `f^*F` at a geometric point `s` of `X` is
the stalk of `F` at `s ≫ f`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section Sheaves

end Sheaves

section Stalks

/-- The composite geometric point `s ≫ f` of `Y`. -/
def GeomPt.map (s : GeomPt X) : GeomPt Y where
  Ω := s.Ω
  pt := s.pt ≫ f

end Stalks

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Res =====
section

/-!
# S4-EtSheaves, part 6: restriction along an etale map

For an etale `g : U ⟶ X`, `etComp g : U.Etale ⥤ X.Etale` (composition with `g`) is continuous, so
restriction `res g` (precomposition with `etComp g`) maps sheaves to sheaves. It is left adjoint to
`g_*`, hence `g^* ≅ res g` (`pullIsoRes`): the sections of `g^*F` over `W` are `F(W → U → X)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

/-- `etComp g` preserves covers. -/
theorem etComp_coverPreserving :
    CoverPreserving U.smallEtaleTopology X.smallEtaleTopology (etComp g) where
  cover_preserve {V} {R} hR := by
    rw [mem_smallEtale_iff] at hR ⊢
    intro z
    obtain ⟨W, φ, w, hφ, hw⟩ := hR z
    exact ⟨_, (etComp g).map φ, w, R.image_mem_functorPushforward (etComp g) hφ, hw⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Closed =====
section

/-!
# S4-EtSheaves, part 14: `i_*` vanishes off `Z`

For `i : Z ⟶ X` and an etale `j : U ⟶ X` whose image misses the image of `i`, the restriction
`j^* i_* G` is the zero sheaf: its values are those of `G` on the empty schemes `W ×_X Z`.
Hence the stalks of `i_* G` vanish at geometric points outside the (closed) image of `i`, every
map `j_! G' ⟶ i_* G` is zero, and `j_! j^* F ⟶ F ⟶ i_* i^* F` is a complex.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

/-- On an etale scheme with empty underlying space, every sheaf has zero value. -/
theorem isZero_obj_of_isEmpty {Y : Scheme.{u}} (G : EtSh Λ Y) (V : Y.Etale)
    (hV : IsEmpty V.left) : IsZero (G.obj.obj (op V)) := by
  have h : (⊥ : Sieve V) ∈ Y.smallEtaleTopology V :=
    (mem_smallEtale_iff V ⊥).2 (fun x => (hV.false x).elim)
  exact (IsZero.iff_id_eq_zero _).2 ((Sheaf.isTerminalOfBotCover G V h).hom_ext _ _)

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

/-- CHR (1): for `σ ≠ 1` there are `a b` with `∑ a_j b_j = 1` and `∑ a_j σ(b_j) = 0`. -/
theorem exists_pair (hI : ∀ m : Ideal B, m.IsMaximal → m.inertia G = ⊥) {σ : G} (hσ : σ ≠ 1) :
    ∃ (n : ℕ) (a b : Fin n → B), ∑ i, a i * b i = 1 ∧ ∑ i, a i * σ • b i = 0 := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp (one_mem_span_sub hI hσ)
  have hc' : ∑ i : c.support, c i * σ • (i : B) - ∑ i : c.support, c i * (i : B) = 1 := by
    rw [Finset.sum_coe_sort c.support (fun i => c i * σ • i), Finset.sum_coe_sort c.support (fun i => c i * i),
      ← Finset.sum_sub_distrib]
    simpa only [Finsupp.sum, mul_sub] using hc
  let a : Option c.support → B := fun o => o.elim (∑ i : c.support, c i * σ • (i : B)) fun i => -c i
  let b : Option c.support → B := fun o => o.elim 1 fun i => (i : B)
  obtain ⟨n, a', b', h⟩ := exists_fin_of_fintype a b
  refine ⟨n, a', b', ?_, ?_⟩
  · rw [h (fun u v => u * v), Fintype.sum_option]
    simp only [a, b, Option.elim, neg_mul, Finset.sum_neg_distrib, mul_one]
    linear_combination hc'
  · rw [h (fun u v => u * σ • v), Fintype.sum_option]
    simp only [a, b, Option.elim, neg_mul, Finset.sum_neg_distrib, smul_one, mul_one]
    ring

end Pair

section Trace

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
  [MulSemiringAction G B] [IsGaloisGroup G A B]

variable [FaithfulSMul A B]

variable {A G} {n : ℕ} {x y : Fin n → B}

theorem sum_chr (h : CHR G x y) (c : G → B) : ∑ j, (∑ σ : G, σ • y j * c σ) * x j = c 1 := by
  calc _ = ∑ σ : G, c σ * ∑ j, x j * σ • y j := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => by ring
    _ = c 1 := by
        rw [Finset.sum_eq_single (1 : G) (fun σ _ hσ => by rw [h.ne σ hσ, mul_zero])
          (fun h1 => absurd (Finset.mem_univ _) h1)]
        simp only [one_smul, h.one, mul_one]

end Trace

section Torsor

end Torsor

section Etale

end Etale

end GalEt

end RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end RamanujanPetersson.GalCover

end

end

-- ===== S4.Def_RP_EtSheaves_StalkRes =====
section

/-!
# S4-EtSheaves, part 38: stalks of a restriction, on germs

For an etale `g : U ⟶ X` and a geometric point `t` of `U`, `resFib g t Λ F : (res g F)_t ⟶ F_(t ≫ g)` sends the germ of
`z ∈ F(W → U → X)` at a lift `b : Spec Ω ⟶ W` (over `U`) to the germ of `z` at `b` viewed as a lift over `X`
(`liftX`). It is bijective (`resFib_surjective`: every neighbourhood of `t ≫ g` is refined by one of the form
`W ×_X U`; `resFib_injective`: a neighbourhood over `X` of a lift over `U` is again etale over `U`, `etLift`), so it is
an isomorphism `resFibIso` with an explicit germ formula (`resFib_germ`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] (t : GeomPt U)

/-- A lift of `t` into `W` over `U` is a lift of `t ≫ g` into `W` over `X`. -/
def liftX {W : U.Etale} (b : t.point.fiber.obj W) : (t.map g).point.fiber.obj ((etComp g).obj W) :=
  let b' : CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget U).obj W := b
  (Over.homMk b'.left ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (Over.w b'))) :
    CategoryTheory.Over.mk (t.pt ≫ g) ⟶ (Scheme.Etale.forget X).obj ((etComp g).obj W))

theorem liftX_left {W : U.Etale} (b : t.point.fiber.obj W) :
    (show CategoryTheory.Over.mk (t.pt ≫ g) ⟶ (Scheme.Etale.forget X).obj ((etComp g).obj W) from
      liftX g t b).left = (show CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget U).obj W from b).left := rfl

theorem liftX_map {W W' : U.Etale} (f : W ⟶ W') (b : t.point.fiber.obj W) :
    liftX g t (t.point.fiber.map f b) = (t.map g).point.fiber.map ((etComp g).map f) (liftX g t b) :=
  Over.OverMorphism.ext rfl

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Faith =====
section

/-!
# S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base

Germs of constant sections span the stalks of a constant sheaf (`constUnit_germ`); a section of a constant sheaf
has locally constant germs (`germ_constSh`, from local surjectivity of sheafification), so for maps `φ ψ` of constant
sheaves with finite source the locus of geometric points where their stalks agree is locally constant
(`constMap_stalk_locConst`). Transporting along a common etale trivialisation (`exists_common_triv`) gives the same
for `φ ψ : F ⟶ G` with `F` lisse and `G` locally constant (`stalkEq_locConst`). Headline: on a connected `X`, the stalk
functor at ANY geometric point is faithful on such maps (`stalk_faithful`, `stalkF_map_injective`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

namespace GeomPt

variable {Y : Scheme.{u}} (t : GeomPt Y)

/-- The fibre element of `t` over the identity `Y → Y`. -/
def top : t.point.fiber.obj (etId Y) :=
  (Over.homMk t.pt (Category.comp_id t.pt) :
    CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget Y).obj (etId Y))

/-- The fibre over the identity is a singleton. -/
theorem eq_top (b : t.point.fiber.obj (etId Y)) : b = t.top := by
  let b' : CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget Y).obj (etId Y) := b
  have hw : b'.left ≫ 𝟙 Y = t.pt := Over.w b'
  show b' = _
  exact Over.OverMorphism.ext ((Category.comp_id _).symm.trans hw)

/-- A geometric point lifts through an etale `W` at any point over its centre. -/
theorem exists_fiber (W : Y.Etale) (w : W.left) (hw : W.hom w = t.center) :
    Nonempty (t.point.fiber.obj W) := by
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed W.hom t.pt w hw
  exact ⟨(Over.homMk l hl : CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget Y).obj W)⟩

/-- The centre of `t` is in the image of any `W` with a fibre element. -/
theorem center_mem_range {W : Y.Etale} (b : t.point.fiber.obj W) : t.center ∈ Set.range W.hom := by
  let b' : CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget Y).obj W := b
  let l : Spec (CommRingCat.of t.Ω) ⟶ W.left := b'.left
  have hw : l ≫ W.hom = t.pt := Over.w b'
  exact ⟨l default, by rw [← Scheme.Hom.comp_apply, hw]; rfl⟩

end GeomPt

variable {X : Scheme.{u}}

/-- Lift a geometric point through an etale map at a chosen point over its centre. -/
theorem exists_geomPt_lift {Y : Scheme.{u}} (h : Y ⟶ X) [Etale h] (s : GeomPt X) (y : Y)
    (hy : h y = s.center) : ∃ t : GeomPt Y, t.center = y ∧ t.map h = s := by
  obtain ⟨Ω, pt⟩ := s
  obtain ⟨l, hl, hl2⟩ := Scheme.exists_fac_of_etale_of_isSepClosed h pt y hy
  exact ⟨⟨Ω, l⟩, hl2, by rw [← hl]; rfl⟩

end RamanujanPetersson.EtSheaves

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

/-- An automorphism `τ` of `Spec Ω` over `X` as an endomorphism of the point `s` (lifts `a ↦ τ ≫ a`). -/
def autHom (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt) :
    s.point ⟶ s.point :=
  ⟨Functor.whiskerLeft (Scheme.Etale.forget X)
    (coyoneda.map (Over.homMk τ hτ : CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt).op)⟩

end GeomPt

variable {X : Scheme.{u}}

/-- `σ ∈ Gal(Ω/κ(x))` as an automorphism of `Spec Ω`. -/
def galSpec (x : X) (σ : Gal x) :
    Spec (CommRingCat.of (SeparableClosure (X.residueField x))) ⟶
      Spec (CommRingCat.of (SeparableClosure (X.residueField x))) :=
  Spec.map (CommRingCat.ofHom (σ : SeparableClosure (X.residueField x) →+* SeparableClosure (X.residueField x)))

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

/-- A point of the fibre of `s` over `U` as a lift `Spec Ω ⟶ U` over `X`. -/
def liftOf {U : X.Etale} (a : s.point.fiber.obj U) :
    CategoryTheory.Over.mk s.pt ⟶ (Scheme.Etale.forget X).obj U := a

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

/-- The geometric point of `Y` given by a lift `l` of a geometric point `s` of `X`. -/
def liftPt (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) : GeomPt (SY C) where
  Ω := s.Ω
  pt := l

section Act

end Act

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtCompact_Exact =====
section

/-!
# S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)

Exactness is detected on stalks (`exact_iff_stalk`, `exact_of_family`):
* `f^*` for every `f`: `(f^*F)_s ≅ F_(s ≫ f)` (`pullStalkIso`);
* `i_*` for a closed immersion `i`: at points of `Z`, `i_* ⋙ (t ≫ i)-stalk ≅ t-stalk` (counit iso),
  off `Z` the stalks vanish;
* `j_!` for an open immersion `j`: `lshStalkIso` on the image, zero stalks off it.
Each functor is additive and preserves homology, hence preserves finite limits and colimits.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

/-- If `G ⋙ s-stalk ≅ t-stalk`, then `G` maps exact complexes to complexes exact at `s`. -/
theorem exact_stalk_of_natIso {X Y : Scheme.{u}} {G : EtSh Λ Y ⥤ EtSh Λ X}
    [G.PreservesZeroMorphisms] (s : GeomPt X) (t : GeomPt Y) (e : G ⋙ s.stalkF Λ ≅ t.stalkF Λ)
    (S : ShortComplex (EtSh Λ Y)) (hS : S.Exact) : ((S.map G).map (s.stalkF Λ)).Exact := by
  rw [← ShortComplex.map_comp]
  exact (ShortComplex.exact_iff_of_iso (S.mapNatIso e)).2 (hS.map _)

section Pull

end Pull

section Closed

end Closed

section Open

end Open

end RamanujanPetersson.EtCompact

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

theorem isIso_fromSpecResidueField {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] (y : X) :
    IsIso (X.fromSpecResidueField y) := by
  haveI := subsingleton_of_isIso x0
  obtain rfl : y = x0 := Subsingleton.elim y x0
  infer_instance

/-- Fibre elements of a geometric point are equal when their underlying morphisms are. -/
theorem fiber_ext {X : Scheme.{u}} (s : GeomPt X) {U : X.Etale} {a b : s.point.fiber.obj U}
    (h : (s.liftOf a).left = (s.liftOf b).left) : a = b := by
  show s.liftOf a = s.liftOf b
  exact Over.OverMorphism.ext h

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)]

/-- A lift `Spec ψ` of `geomPtAt x0` through `Spec φ ≫ (Spec κ(x0) ≅ X)` is a `κ(x0)`-embedding: `φ ≫ ψ = ι`. -/
theorem lift_eq {R : CommRingCat.{u}} (φ : X.residueField x0 ⟶ R)
    (ψ : R ⟶ CommRingCat.of (SeparableClosure (X.residueField x0)))
    (h : Spec.map ψ ≫ Spec.map φ ≫ X.fromSpecResidueField x0 = (geomPtAt x0).pt) :
    φ ≫ ψ = CommRingCat.ofHom (algebraMap (X.residueField x0) (SeparableClosure (X.residueField x0))) := by
  apply Spec.map_injective
  apply (cancel_mono (X.fromSpecResidueField x0)).1
  rw [Spec.map_comp, Category.assoc]
  exact h

variable (E : IntermediateField (X.residueField x0) (SeparableClosure (X.residueField x0)))
  [FiniteDimensional (X.residueField x0) E]

theorem specPt_w : Spec.map (CommRingCat.ofHom (E.val : E →+* SeparableClosure (X.residueField x0))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x0) E)) ≫ X.fromSpecResidueField x0 =
      (geomPtAt x0).pt := by
  have e : CommRingCat.ofHom (algebraMap (X.residueField x0) E) ≫
      CommRingCat.ofHom (E.val : E →+* SeparableClosure (X.residueField x0)) =
      CommRingCat.ofHom (algebraMap (X.residueField x0) (SeparableClosure (X.residueField x0))) := by
    ext r
    rfl
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ X.fromSpecResidueField x0) ((Spec.map_comp _ _).symm.trans (congrArg Spec.map e)))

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

theorem mem_eqSub {U : X.Etale} (β : Φ.fiber.obj U → M) :
    β ∈ eqSub Φ act Λ ρ U ↔ ∀ (σ : Γ) (a : Φ.fiber.obj U), β ((act σ).app U a) = ρ σ (β a) := Iff.rfl

/-- Restriction of equivariant maps along `f : U ⟶ V`. -/
def eqRes {U V : X.Etale} (f : U ⟶ V) : eqSub Φ act Λ ρ V →ₗ[Λ] eqSub Φ act Λ ρ U where
  toFun β := ⟨β.1 ∘ Φ.fiber.map f, (mem_eqSub Φ act Λ ρ _).2 fun σ a => by
    change β.1 (Φ.fiber.map f ((act σ).app U a)) = ρ σ (β.1 (Φ.fiber.map f a))
    rw [← NatTrans.naturality_apply]
    exact (mem_eqSub Φ act Λ ρ _).1 β.2 σ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation at a fibre element. -/
def evAt (U : X.Etale) (a : Φ.fiber.obj U) : eqSub Φ act Λ ρ U →ₗ[Λ] M where
  toFun β := β.1 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Unit

end Unit

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_SpecHom =====
section

/-!
# S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps

An equivariant linear map `f : M → N` gives a morphism `skyMap f : skyG(M) ⟶ skyG(N)` of sheaves of equivariant maps
(post-composition), compatible with evaluation (`skyMap_evG_apply`). Over a field (`X ≅ Spec κ(x0)`) the descent unit
is natural (`descUnit_natural`), its inverse on stalks is evaluation (`inv_descUnit_apply`), and taking stalks is a
bijection from sheaf morphisms `F ⟶ G` onto `Gal(Ω/κ(x0))`-equivariant maps `F_x̄ → G_x̄` (`specField_homEquiv`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Map

variable {X : Scheme.{u}} (Φ : GrothendieckTopology.Point.{u} (Scheme.smallEtaleTopology X)) {Γ : Type u}
  (act : Γ → (Φ.fiber ⟶ Φ.fiber)) (Λ : Type u) [CommRing Λ] {M N : Type u} [AddCommGroup M] [Module Λ M]
  [AddCommGroup N] [Module Λ N] (ρ : Γ → (M →ₗ[Λ] M)) (ρN : Γ → (N →ₗ[Λ] N)) (f : M →ₗ[Λ] N)
  (hf : ∀ σ : Γ, f ∘ₗ ρ σ = ρN σ ∘ₗ f)

/-- Post-composition with an equivariant `f` on equivariant maps over `U`. -/
def eqMap (U : X.Etale) : eqSub Φ act Λ ρ U →ₗ[Λ] eqSub Φ act Λ ρN U where
  toFun β := ⟨f ∘ β.1, (mem_eqSub Φ act Λ ρN _).2 fun σ a => by
    change f (β.1 ((act σ).app U a)) = ρN σ (f (β.1 a))
    rw [(mem_eqSub Φ act Λ ρ _).1 β.2 σ a]
    exact LinearMap.congr_fun (hf σ) (β.1 a)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

end Map

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_Pt =====
section

/-!
# S4-EtCompact, part 14: cohomology of a separably closed point (O6d / O7 in dimension 0)

For a scheme `X` with a point `x0` such that `Spec κ(x0) ⟶ X` is an isomorphism (`X` "is" `Spec κ(x0)`) and
`Gal(κ(x0)^sep/κ(x0))` trivial (e.g. `κ(x0)` separably closed: `gal_subsingleton`), the unit sheaf `Λ_X` is
projective (`unitSh_projective`, via the S4-EtSheaves Galois description `specField_homEquiv`), hence
**`H^n(X, F) = 0` for `n ≥ 1`** (`H_eq_zero_of_point`, `H_subsingleton_of_point`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

/-- The absolute Galois group of a separably closed residue field is trivial. -/
theorem gal_subsingleton {X : Scheme.{u}} (x : X) [IsSepClosed (X.residueField x)] : Subsingleton (Gal x) := by
  constructor
  intro σ τ
  apply AlgEquiv.ext
  intro y
  obtain ⟨c, rfl⟩ := IsSepClosed.algebraMap_surjective (k := X.residueField x)
    (K := SeparableClosure (X.residueField x)) y
  rw [AlgEquiv.commutes, AlgEquiv.commutes]

end RamanujanPetersson.EtCompact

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

variable {U : Scheme.{u}} (g : X ⟶ U) (V : U.Etale) {B : CommRingCat.{u}} (e : V.left ⟶ Spec B)

/-- The ring map `B → Ω` of `Spec Ω → g^* V → V → Spec B` at a fibre point `a`. -/
def phi (a : (geomPtAt x).point.fiber.obj ((etPull g).obj V)) : B ⟶ CommRingCat.of (geomPtAt x).Ω :=
  Spec.preimage (((geomPtAt x).liftOf a).left ≫ pullback.fst V.hom g ≫ e)

end Phi

/-- On the structure map of `B`, the ring map of a lift is the ring map of `Spec Ω → X → U = Spec A`. -/
theorem preimage_comp {B A : CommRingCat.{u}} {g : X ⟶ Spec A} {V : (Spec A).Etale} {e : V.left ⟶ Spec B}
    (φB : A ⟶ B) (he : e ≫ Spec.map φB = V.hom) (L : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ pullback V.hom g)
    (hw : L ≫ pullback.snd V.hom g = (geomPtAt x).pt) :
    φB ≫ Spec.preimage (L ≫ pullback.fst V.hom g ≫ e) = Spec.preimage ((geomPtAt x).pt ≫ g) := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map φB) (Spec.map_preimage _)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (L ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (pullback.fst V.hom g ≫ ·) he)))).trans ?_
  refine (congrArg (L ≫ ·) pullback.condition).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ g) hw).trans ?_
  exact (Spec.map_preimage _).symm

end RamanujanPetersson.EtCompact.FibPt

end

end

-- ===== S4.Def_RP_EtSheaves_Trans =====
section

/-!
# S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element

For an etale `W → X` and two lifts `a, b : Spec Ω → W` of the geometric point `geomPtAt x` (`Ω = κ(x)^sep`) that hit
the same point `w` of `W`, there is `σ ∈ Gal(Ω/κ(x))` with `σ · a = b` (`exists_galAct_eq`): both lifts are
`κ(x)`-embeddings `κ(w) → Ω`, which differ by an automorphism of the normal extension `Ω`. Consequently the germs of a
section at `a` and `b` differ by `σ` (`exists_germ_galRep`), with `σ` independent of the sheaf.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace Trans

variable {X : Scheme.{u}} (x : X)

/-- A morphism `Spec κ(w) ⟶ ...` description of a lift: `Spec α ≫ (Spec κ(w) → W) ≫ W → X = geomPtAt x` forces
`w ↦ x` and `α ∘ κ(x → w) = ι`. -/
theorem lift_cond {W : Scheme.{u}} (g : W ⟶ X) (w : W)
    (α : W.residueField w ⟶ CommRingCat.of (SeparableClosure (X.residueField x)))
    (h : (Spec.map α ≫ W.fromSpecResidueField w) ≫ g = (geomPtAt x).pt) :
    ∃ e : g w = x, g.residueFieldMap w ≫ α =
      (X.residueFieldCongr e).hom ≫ CommRingCat.ofHom (algebraMap (X.residueField x) _) := by
  have h' : Spec.map (g.residueFieldMap w ≫ α) ≫ X.fromSpecResidueField (g w) =
      Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x)))) ≫
        X.fromSpecResidueField x := by
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    rw [Category.assoc] at h
    exact h
  have h2 : (⟨g w, g.residueFieldMap w ≫ α⟩ : Σ y : X, X.residueField y ⟶ _) =
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x)))⟩ :=
    (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).symm.injective h'
  exact Scheme.SpecToEquivOfField_eq_iff.1 h2

end Trans

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_FullAbs =====
section

/-!
# S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)

Let `x0 : X` lie in every nonempty open subset of `X`, `F, G` etale sheaves on `X` with `G` locally constant, and
suppose `G` has *charts*: every point of every etale `U → X` has an etale neighbourhood `T → X` mapping to `U` on which
`G` is constant and which has at most one point over `x0` (`HChart`). Then every Galois-equivariant linear map
`f : F_x̄₀ → G_x̄₀` of stalks at `x̄₀ = geomPtAt x0` is the stalk of a sheaf map `φ : F ⟶ G` (`full`).

Proof: a section `y ∈ G(U)` is *good* for `z ∈ F(U)` when its germ at every lift of `x̄₀` is `f` of the germ of `z`.
Good sections are unique (generic germs determine sections, `GenUniq.eq_of_germ`), exist on charts
(`LocalEx.exists_good`), hence glue to a good section on every `U`; `φ_U z` is that section.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace FullAbs

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X)

variable {F G : EtSh Λ X} (f : stalk Λ F x0 →ₗ[Λ] stalk Λ G x0)

/-- Germs of restrictions. -/
theorem germ_map (P : EtSh Λ X) {U V : X.Etale} (g : V ⟶ U) (a : (geomPtAt x0).point.fiber.obj V)
    (s : P.obj.obj (op U)) :
    ((geomPtAt x0).point.toPresheafFiber V a P.obj).hom ((P.obj.map g.op).hom s) =
      ((geomPtAt x0).point.toPresheafFiber U ((geomPtAt x0).point.fiber.map g a) P.obj).hom s :=
  congrArg (fun φ => φ.hom s) (GrothendieckTopology.Point.toPresheafFiber_w (Φ := (geomPtAt x0).point) g a P.obj)

end FullAbs

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_H0 =====
section

/-!
# S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk

* `galRep_unitSh`: `Gal(κ(x)^sep/κ(x))` acts trivially on the stalks of `Λ_X`;
* `h0Eval G x : H⁰(X, G) →+ G_x̄`, evaluation of a global section at `1 ∈ (Λ_X)_x̄ ≅ Λ`; it lands in the
  Galois invariants (`h0Eval_mem`);
* **`h0Equiv`**: for `A` a noetherian integrally closed domain and `G` lisse on `Spec A`,
  `H⁰(Spec A, G) ≃+ (G_η̄)^{Gal(η)}`; `fibRep_invariants`: the same submodule is the `π₁`-invariants of the
  fibre representation, so `H⁰(Spec A, G) ≃+ (G_η̄)^{π₁}` (`h0EquivPi1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr

universe u

section General

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]

/-- Stalk functors are additive (they preserve binary coproducts, hence biproducts). -/
instance stalkF_additive' (s : GeomPt X) : (s.stalkF Λ).Additive := by
  have : PreservesColimitsOfShape (Discrete WalkingPair) (s.stalkF Λ) :=
    PreservesFiniteColimits.preservesFiniteColimits _
  have : PreservesBinaryBiproducts (s.stalkF Λ) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Twist =====
section

/-!
# S4-EtCompact, part 45: every Galois character is an obstruction (P2 of curve core v4)

`X` with `X.fromSpecResidueField x0` an isomorphism ("`X = Spec κ(x0)`"), `ι : N ⟶ I` a monomorphism into an
injective sheaf, `Gal(Ω/κ(x0))` acting trivially on `N_x̄`.

* `twAct x0 χ`: the twisted action `σ (n, c) = (n + c • χ σ, c)` on `N_x̄ × Λ`;
* **`exists_twist_lift`**: for every additive `χ : Gal x0 → N_x̄` vanishing on an open subgroup there is `m ∈ I_x̄`
  with `σ m - m = ι(χ σ)` for all `σ` (`H¹(G, I_x̄) = 0`): the twisted module is the stalk of a sheaf `E`
  (`specField_essSurj`), `N ⟶ E` is the equivariant inclusion (`specField_homEquiv`), extend `ι` along it
  (`I` injective) and take the image of `(0, 1)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Twist

open RamanujanPetersson.EtSheaves

variable {X : Scheme.{u}} (x0 : X) {Λ : Type u} [CommRing Λ]

section Mod

variable {M : Type u} [AddCommGroup M] [Module Λ M]

/-- The twisted action on `M × Λ`: `σ (n, c) = (n + c • χ σ, c)`. -/
def twAct (χ : Gal x0 → M) (σ : Gal x0) : (M × Λ) →ₗ[Λ] (M × Λ) :=
  LinearMap.prod (LinearMap.fst Λ M Λ + (LinearMap.snd Λ M Λ).smulRight (χ σ)) (LinearMap.snd Λ M Λ)

end Mod

end RamanujanPetersson.EtCompact.Twist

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

theorem objD_comp_h (e : ExtraCodeg X) (n : ℕ) :
    AlternatingCofaceMapComplex.objD X (n + 1) ≫ e.h (n + 1) =
      𝟙 _ - e.h n ≫ AlternatingCofaceMapComplex.objD X n := by
  rw [AlternatingCofaceMapComplex.objD, AlternatingCofaceMapComplex.objD, Preadditive.sum_comp,
    Preadditive.comp_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, e.h_δ₀,
    e.h_δ_succ]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]

end Htpy

section Fib

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C] (P : C ⥤ Type w)
  [PreservesFiniteLimits P] {V W : C} (f : V ⟶ W)

theorem fib_ext {n : ℕ} (x y : P.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f)))
    (h : ∀ j, P.map (WidePullback.π (fun _ : Fin (n + 1) => f) j) x =
      P.map (WidePullback.π (fun _ : Fin (n + 1) => f) j) y) : x = y := by
  apply (Types.isLimitEquivSections (fibLim P f n)).injective
  apply Subtype.ext
  funext j
  rcases j with _ | j
  · have e : ∀ z, ((Types.isLimitEquivSections (fibLim P f n)) z).1 none =
        P.map f (((Types.isLimitEquivSections (fibLim P f n)) z).1 (some 0)) := fun z =>
      (((Types.isLimitEquivSections (fibLim P f n)) z).2
        (WidePullbackShape.Hom.term (J := Fin (n + 1)) 0)).symm
    rw [e x, e y]
    exact congrArg (P.map f) (h 0)
  · exact h j

theorem exists_fib {n : ℕ} (a : Fin (n + 1) → P.obj V) (w : P.obj W) (ha : ∀ j, P.map f (a j) = w) :
    ∃ x : P.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f)),
      ∀ j, P.map (WidePullback.π (fun _ : Fin (n + 1) => f) j) x = a j := by
  let s : (WidePullbackShape.wideCospan W (fun _ : Fin (n + 1) => V) (fun _ => f) ⋙ P).sections :=
    ⟨fun j : WidePullbackShape (Fin (n + 1)) => match j with
      | none => w
      | some j => a j, by
      rintro (_ | j) (_ | j') (g : WidePullbackShape.Hom _ _)
      · cases g
        exact Functor.map_id_apply
          (WidePullbackShape.wideCospan W (fun _ : Fin (n + 1) => V) (fun _ => f) ⋙ P) _ _
      · cases g
      · cases g
        exact ha j
      · cases g
        exact Functor.map_id_apply
          (WidePullbackShape.wideCospan W (fun _ : Fin (n + 1) => V) (fun _ => f) ⋙ P) _ _⟩
  refine ⟨(Types.isLimitEquivSections (fibLim P f n)).symm s, fun j => ?_⟩
  exact Types.isLimitEquivSections_symm_apply (fibLim P f n) s (some j)

variable {P f} (σ : P.obj W → P.obj V) (hσ : ∀ w, P.map f (σ w) = w)

/-- The family `(σ (base x), π₀ x, …, πₙ x)`. -/
def consFun {n : ℕ} (x : P.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f))) :
    Fin (n + 2) → P.obj V :=
  Fin.cons (σ (P.map (WidePullback.base (fun _ : Fin (n + 1) => f)) x))
    (fun j => P.map (WidePullback.π (fun _ : Fin (n + 1) => f) j) x)

end Fib

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_CechSky =====
section

/-!
# S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)

* `Cech.ExtraCodeg.ofIso`, `Cech.ExtraCodeg.ofPi`: extra codegeneracies transport along isomorphisms of
  cosimplicial modules and pass to products.
* `Cech.fiber_map_surjective`: a point of a site is surjective on fibres along a covering arrow.
* `Cech.skyCodeg`: for a point `Φ` and an arrow `f` with a section of `Φ.fiber.map f`, the Cech cosimplicial module
  `n ↦ (Φ.skyscraperPresheaf M)(N_n)` of `f` has extra codegeneracies.
* **`Cech.godCodeg`, `Cech.god_cech_exactAt`**: for a covering arrow `f` and any family of points, the Cech complex
  of `f` with values in the product sheaf `∏ᵢ (Φ i).skyscraperSheaf (M i)` is exact in degrees `≥ 1`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe v u w w'

section Transfer

variable {Λ : Type w'} [CommRing Λ]

/-- Extra codegeneracies transport along an isomorphism of cosimplicial modules. -/
def ExtraCodeg.ofIso {X Y : SimplexCategory ⥤ ModuleCat.{w} Λ} (φ : X ≅ Y) (e : ExtraCodeg Y) :
    ExtraCodeg X where
  h n := φ.hom.app _ ≫ e.h n ≫ φ.inv.app _
  h_δ₀ n := by
    have h0 := e.h_δ₀ n
    dsimp only [CosimplicialObject.δ] at h0 ⊢
    rw [NatTrans.naturality_assoc, reassoc_of% h0, Iso.hom_inv_id_app]
  h_δ_succ n j := by
    have h1 := e.h_δ_succ n j
    dsimp only [CosimplicialObject.δ] at h1 ⊢
    rw [NatTrans.naturality_assoc, reassoc_of% h1, NatTrans.naturality]
    simp only [Category.assoc]

end Transfer

section Sky

end Sky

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

/-- An injective module containing the stalk of `F` at `x`. -/
def godJ (x : Y) : ModuleCat.{u} Λ := Injective.under ((geomPtAt x).point.sheafFiber.obj F)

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

theorem nerve_commSq (n : ℕ) :
    CommSq (dropLast f n) (WidePullback.π (fun _ : Fin (n + 2) => f) (Fin.last (n + 1)))
      (WidePullback.base (fun _ : Fin (n + 1) => f)) f :=
  ⟨by rw [WidePullback.lift_base, WidePullback.π_arrow]⟩

end Gen

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_Cop =====
section

/-!
# S4-EtCompact: finite coproducts of affine etale objects (O8c (B), file C4)

* `exists_affine_refine`: a covering sieve of an affine etale object `T` contains a finite family of arrows from
  affine etale objects that is jointly surjective.
* `cop S`: the coproduct of a family of etale objects (`(cop S).left = ∐ (S k).left`), with `copι`, `copDesc`;
  `cop` of affine objects is affine; `copDesc` is surjective if the family is jointly surjective.
* `sep_of_cover`, **`cop_glue`**: every sheaf glues along the coproduct injections.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Opposite
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Y : Scheme.{u}}

/-- **Finite affine refinement** of a covering sieve of an affine etale object. -/
theorem exists_affine_refine (T : Y.Etale) [IsAffine T.left] (R : Sieve T) (hR : R ∈ Y.smallEtaleTopology T) :
    ∃ (ι : Type u) (_ : Finite ι) (S : ι → Y.Etale) (g : ∀ k, S k ⟶ T),
      (∀ k, IsAffine (S k).left) ∧ (∀ k, R (g k)) ∧ ∀ x : T.left, ∃ k s, (g k).left s = x := by
  classical
  rw [mem_smallEtale_iff] at hR
  choose W g w hg hw using hR
  let a (x : T.left) : (W x).left.affineCover.X ((W x).left.affineCover.idx (w x)) ⟶ (W x).left :=
    (W x).left.affineCover.f _
  let S (x : T.left) : Y.Etale := Scheme.Etale.mk (a x ≫ (W x).hom)
  let h (x : T.left) : S x ⟶ W x := MorphismProperty.Over.homMk (a x) rfl
  have hO : ∀ x, IsOpen (Set.range ((h x ≫ g x).left)) := fun x =>
    ((h x ≫ g x).left).isOpenMap.isOpen_range
  have hcov : (Set.univ : Set T.left) ⊆ ⋃ x, Set.range ((h x ≫ g x).left) := by
    intro x _
    obtain ⟨y, hy⟩ := (W x).left.affineCover.covers (w x)
    refine Set.mem_iUnion.2 ⟨x, y, ?_⟩
    change (g x).left ((W x).left.affineCover.f _ y) = x
    rw [hy, hw]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hO hcov
  refine ⟨t, inferInstance, fun k => S k.1, fun k => h k.1 ≫ g k.1, fun k => ?_,
    fun k => R.downward_closed (hg k.1) _, fun x => ?_⟩
  · change IsAffine ((W k.1).left.affineCover.X _)
    infer_instance
  · obtain ⟨k, hk, s, hs⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨⟨k, hk⟩, s, hs⟩

section Cop

end Cop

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

/-- The lift `Spec Ω ⟶ W` of a fibre point. -/
abbrev fl (x : X) {W : X.Etale} (a : (geomPtAt x).point.fiber.obj W) :
    Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ W.left :=
  ((geomPtAt x).liftOf a).left

end Fib

section Germ

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- The germ module `F_x̄`. -/
abbrev Mx (x : Y) : ModuleCat.{u} Λ := (geomPtAt x).point.presheafFiber.obj F.obj

/-- The unit `F ⟶ x̄_* F_x̄` of the skyscraper adjunction. -/
def ux (x : Y) : F ⟶ (geomPtAt x).point.skyscraperSheaf (Mx F x) :=
  ⟨(geomPtAt x).point.skyscraperPresheafHomEquiv (𝟙 _)⟩

/-- Germs of restrictions. -/
theorem germ_map {V T : Y.Etale} (g : V ⟶ T) (x : Y) (b : (geomPtAt x).point.fiber.obj V)
    (s : F.obj.obj (op T)) :
    ((geomPtAt x).point.toPresheafFiber V b F.obj).hom ((F.obj.map g.op).hom s) =
      ((geomPtAt x).point.toPresheafFiber T ((geomPtAt x).point.fiber.map g b) F.obj).hom s := by
  rw [← ModuleCat.comp_apply, (geomPtAt x).point.toPresheafFiber_w]

/-- A germ vanishes iff the section vanishes on a neighbourhood. -/
theorem exists_nbhd_of_germ_eq_zero {T : Y.Etale} (x : Y) (a : (geomPtAt x).point.fiber.obj T)
    (s : F.obj.obj (op T)) (h : ((geomPtAt x).point.toPresheafFiber T a F.obj).hom s = 0) :
    ∃ (V : Y.Etale) (g : V ⟶ T) (b : (geomPtAt x).point.fiber.obj V),
      (geomPtAt x).point.fiber.map g b = a ∧ (F.obj.map g.op).hom s = 0 := by
  have h' : ((geomPtAt x).point.toPresheafFiber T a F.obj).hom s =
      ((geomPtAt x).point.toPresheafFiber T a F.obj).hom 0 := h.trans (map_zero _).symm
  obtain ⟨V, g, b, hb, hs⟩ := ((geomPtAt x).point.toPresheafFiber_eq_iff' T a s 0).1 h'
  refine ⟨V, g, b, hb, ?_⟩
  have hs' : (F.obj.map g.op).hom s = (F.obj.map g.op).hom 0 := hs
  rw [hs', map_zero]

end Germ

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_GalCd =====
section

/-!
# S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)

* `IsDiscreteRep ρ`: every vector has an open stabiliser;
* **`h2_lcCob`**: for a compact group `G` with `HypL ℓ G` (`cd_ℓ G ≤ 1`), every locally constant 2-cocycle with
  values in a discrete representation killed by `ℓⁿ` is the coboundary of a locally constant 1-cochain (the values of
  the cocycle and their orbits generate a finite `G`-stable subgroup; `CdOne.cd_le_one_of_nsmul` there);
* **`hypL_gal`**: `HypL ℓ Gal(L^sep/L)` for a `C₁` field `L` with a primitive `ℓ`-th root of unity
  (`CdOne.hypL_of_field`; the Kummer closure property is automatic in the separable closure).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology groupCohomology

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.CdOne RamanujanPetersson.Tsen

section Fin

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type*} [AddCommGroup M] [Module Λ M]

variable {ρ : Representation Λ G M}

theorem IsDiscreteRep.lc_orbit (hρ : IsDiscreteRep ρ) (m : M) : IsLocallyConstant fun σ : G => ρ σ m := by
  obtain ⟨H, hH, hm⟩ := hρ m
  exact lc_of_coset H hH _ fun g w hw => by rw [map_mul, Module.End.mul_apply, hm w hw]

end Fin

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_CoInd =====
section

/-!
# S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)

`H ≤ G` a subgroup, `σ` a representation of `H` on `X`.

* `CoInd.sub H σ = {f : G → X | f (h g) = σ h (f g)}` with `G` acting by right translation (`CoInd.rep`);
* `CoInd.unit : X → CoInd` (`H`-equivariant, `unit_equivariant`); `CoInd.map` (functorial, `map_injective`,
  `map_unit`);
* `CoInd.counit : CoInd(Res ρ) → M` for a `G`-representation `ρ` and finitely many cosets (`counit_rep`:
  `G`-equivariant; `counit_unit`: `counit ∘ unit = id`);
* `CoInd.rep_isDiscrete`: co-induction from an open subgroup of finite index preserves discreteness;
  `IsDiscreteRep.comp_subtype`: restriction to a subgroup preserves it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtCompact.CoInd

attribute [local instance] Classical.propDecidable

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] (H : Subgroup G)

section Def

end Def

section Counit

end Counit

section Disc

variable [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : Type*} [AddCommGroup X] [Module Λ X]

/-- Restriction to a subgroup preserves discreteness. -/
theorem _root_.RamanujanPetersson.EtCompact.IsDiscreteRep.comp_subtype {ρ : Representation Λ G X}
    (hρ : IsDiscreteRep ρ) : IsDiscreteRep (ρ.comp H.subtype) := fun m => by
  obtain ⟨K, hKo, hK⟩ := hρ m
  exact ⟨K.comap H.subtype, hKo.preimage continuous_subtype_val, fun s hs => hK s hs⟩

end Disc

end RamanujanPetersson.EtCompact.CoInd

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

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable {ρ}

variable (ρ) (c : G → M)

theorem extRepFun_apply (g : G) (v : M × Λ) : extRepFun ρ c g v = (ρ g v.1 + v.2 • c g, v.2) := rfl

end RepExt

section FromExt

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  {ρ : Representation Λ G M} {E : Type*} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ G E}
  {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}

variable (h : IsRepExt ρ ρE i p) (w : E) (hw : p w = 1)

include h in
theorem IsRepExt.mem_range (g : G) : ρE g w - w ∈ LinearMap.range i := by
  rw [h.exact, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply p (ρE g), h.equiv_p g, sub_self]

/-- The preimage under the injective `i`. -/
def IsRepExt.pre (v : LinearMap.range i) : M := (LinearEquiv.ofInjective i h.inj).symm v

end FromExt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_PtInj =====
section

/-!
# S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)

* `ext_eq_zero_of_coker`: if `Ext¹(A, I/F) = 0` for every injective presentation `F ↪ I`, then
  `Ext^(n+2)(A, -) = 0` (dimension shifting);
* `IsDiscreteRep.lc_apply`: `y ↦ ρ (s y) (u y)` is locally constant (`s` continuous, `u` locally constant);
* `repStab ρ v`: the stabiliser of `v`, as a subgroup;
* `galRep_isDiscrete`: the Galois action on a stalk is discrete;
* **`coboundary_of_injective`**: on `X ≅ Spec κ(x0)`, every locally constant 1-cocycle of `Gal x0` with values in
  the stalk of an injective sheaf `I` is a coboundary (realize the extension `I_x̄ × Λ` as a sheaf `E`; the
  inclusion `I ⟶ E` has a retraction).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne

section Gen

universe w v u'

open Abelian

end Gen

section Rep

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type*} [AddCommGroup M] [Module Λ M] {ρ : Representation Λ G M}

theorem IsDiscreteRep.lc_apply {Y : Type*} [TopologicalSpace Y] (hρ : IsDiscreteRep ρ) {s : Y → G} {u : Y → M}
    (hs : Continuous s) (hu : IsLocallyConstant u) : IsLocallyConstant fun y => ρ (s y) (u y) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y0
  obtain ⟨H, hH, hfix⟩ := hρ (u y0)
  have h1 := (IsLocallyConstant.iff_eventually_eq u).1 hu y0
  have h2 : (fun y => (s y0)⁻¹ * s y) ⁻¹' (H : Set G) ∈ 𝓝 y0 :=
    (continuous_const.mul hs).continuousAt.preimage_mem_nhds
      (hH.mem_nhds (show (s y0)⁻¹ * s y0 ∈ H by rw [inv_mul_cancel]; exact H.one_mem))
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, ← mul_inv_cancel_left (s y0) (s y), map_mul, Module.End.mul_apply, hfix ((s y0)⁻¹ * s y) hy2]

end Rep

section Point

universe u

end Point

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

variable {X : Scheme.{u}}

/-- A point of an etale object over a closed point is closed. -/
theorem isClosed_pt {T : X.Etale} (t : T.left) (ht : IsClosed ({T.hom t} : Set X)) :
    IsClosed ({t} : Set T.left) := by
  have hC : IsClosed (T.hom ⁻¹' {T.hom t}) := ht.preimage T.hom.continuous
  have hD := (isDiscrete_iff_forall_mem_exists_isOpen.1 (T.hom.isDiscrete_preimage_singleton (T.hom t)))
  rw [← closure_subset_iff_isClosed]
  intro t' ht'
  have h1 : t' ∈ T.hom ⁻¹' {T.hom t} :=
    closure_minimal (Set.singleton_subset_iff.2 (show t ∈ T.hom ⁻¹' {T.hom t} from rfl)) hC ht'
  obtain ⟨U, hU, hUt⟩ := hD t' h1
  have ht'U : t' ∈ U := (hUt.symm ▸ Set.mem_singleton t' : t' ∈ U ∩ T.hom ⁻¹' {T.hom t}).1
  obtain ⟨t'', ⟨hU'', rfl⟩⟩ := mem_closure_iff.1 ht' U hU ht'U
  have : t'' ∈ U ∩ T.hom ⁻¹' {T.hom t''} := ⟨hU'', rfl⟩
  rw [hUt] at this
  exact this.symm

/-- Finitely many points of a quasi-compact etale object lie over a closed point. -/
theorem finite_preimage_closed (T : X.Etale) [CompactSpace T.left] (x : X) (hx : IsClosed ({x} : Set X)) :
    (T.hom ⁻¹' {x}).Finite := by
  have hc : IsClosed (T.hom ⁻¹' {x} : Set T.left) := hx.preimage T.hom.continuous
  exact hc.isCompact.finite (T.hom.isDiscrete_preimage_singleton x)

end Top

section Supp

end Supp

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_PtSub =====
section

/-!
# S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point

`X ≅ Spec κ(x0)`, `H ≤ Gal x0` an open subgroup.

* `inj_extend`: for an injective sheaf `I`, the stalk `I_x̄` is injective among discrete Galois modules;
* **`coboundary_of_injective_sub`**: `H`-cocycles in `I_x̄` are coboundaries (co-induction `CoInd` + `inj_extend`);
* `PtH2Sub`, `ptH2Sub_of_hypL`: `H²(H, F_x̄) = 0` from `HypL ℓ (Gal x0)` (`hypL_subgroup`);
* **`coboundary_of_coker_sub`**: `H`-cocycles in `(I/F)_x̄` are coboundaries when `H²(H, F_x̄) = 0`;
* **`lift_fixed_sub`**: an `H`-fixed element of `(I/N)_x̄` lifts to an `H`-fixed element of `I_x̄` when
  `H¹(H, N_x̄) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSub

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- `Gal x0 ⧸ H` (right cosets) is finite for an open subgroup `H`. -/
theorem finite_rc (H : Subgroup (Gal x0)) (hH : IsOpen (H : Set (Gal x0))) : Finite (CoInd.RC H) :=
  have : Finite (Gal x0 ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm

end RamanujanPetersson.EtCompact.PtSub

end

end

-- ===== S4.Def_RP_EtCompact_GPtIso =====
section

/-!
# S4-EtCompact, B1d: isomorphic geometric points, and the generic point through `g`

* `ptIso e`: an isomorphism `Over.mk s.pt ≅ Over.mk t.pt` of geometric points gives an isomorphism of points of the
  small étale site; `epi_of_ptIso`: stalk maps are epi together;
* `overIsoGeomPtAt`: a geometric point `Spec Ω' → Spec κ(x) → X` with `Ω'` separable over `κ(x)` is isomorphic
  to `geomPtAt x` (`IsSepClosure.equiv`);
* **`genPtIso A`**: `geomPtAt η ≅ comapPt g (geomPtAt x0)` for `g = gen A : Spec κ(η) ⟶ Spec A`;
* **`isZero_stalk_cokernel`**: the stalk of `coker φ` at `η` vanishes when `φ` is epi on the `comapPt` stalks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GPtIso

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac

universe u

section General

variable {X : Scheme.{u}}

/-- An isomorphism of geometric points gives an isomorphism of points of the small étale site. -/
def ptIso {s t : GeomPt X} (e : CategoryTheory.Over.mk s.pt ≅ CategoryTheory.Over.mk t.pt) : s.point ≅ t.point :=
  let F : t.point.fiber ≅ s.point.fiber := Functor.isoWhiskerLeft (Scheme.Etale.forget X) (coyoneda.mapIso e.op)
  { hom := ⟨F.hom⟩
    inv := ⟨F.inv⟩
    hom_inv_id := by ext : 1; exact F.inv_hom_id
    inv_hom_id := by ext : 1; exact F.hom_inv_id }

variable (Λ : Type u) [CommRing Λ]

theorem epi_of_ptIso {Φ₁ Φ₂ : (Scheme.smallEtaleTopology X).Point} (e : Φ₁ ≅ Φ₂) {F G : EtSh Λ X} (φ : F ⟶ G)
    (h : Epi (Φ₂.sheafFiber.map φ)) : Epi (Φ₁.sheafFiber.map φ) := by
  have w := (ptIsoSheafFiber Λ e).hom.naturality φ
  have : Epi ((ptIsoSheafFiber Λ e).hom.app F ≫ Φ₁.sheafFiber.map φ) := by
    rw [← w]
    infer_instance
  exact epi_of_epi ((ptIsoSheafFiber Λ e).hom.app F) _

theorem isZero_cokernel (s : GeomPt X) {F G : EtSh Λ X} (φ : F ⟶ G) (h : Epi ((s.stalkF Λ).map φ)) :
    IsZero ((s.stalkF Λ).obj (cokernel φ)) :=
  (isZero_cokernel_of_epi ((s.stalkF Λ).map φ)).of_iso (PreservesCokernel.iso (s.stalkF Λ) φ)

/-- A geometric point `Spec Ω' → Spec κ(x) → X` with `Ω'` separable over `κ(x)` is isomorphic to `geomPtAt x`. -/
def overIsoGeomPtAt (x : X) (s : GeomPt X) (φ : X.residueField x ⟶ CommRingCat.of s.Ω)
    (hs : s.pt = Spec.map φ ≫ X.fromSpecResidueField x)
    (hsep : @Algebra.IsSeparable (X.residueField x) s.Ω _ _ φ.hom.toAlgebra) :
    CategoryTheory.Over.mk s.pt ≅ CategoryTheory.Over.mk (geomPtAt x).pt :=
  letI : Algebra (X.residueField x) s.Ω := φ.hom.toAlgebra
  haveI : IsSepClosure (X.residueField x) s.Ω := ⟨inferInstance, hsep⟩
  let σ : SeparableClosure (X.residueField x) ≃ₐ[X.residueField x] s.Ω := IsSepClosure.equiv _ _ _
  Over.isoMk (Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op) (by
    refine Eq.trans ?_ hs.symm
    change Spec.map σ.toRingEquiv.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x)))) ≫
        X.fromSpecResidueField x = _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext r
    exact σ.commutes r)

end General

section Gen

end Gen

end RamanujanPetersson.EtCompact.GPtIso

end

end

-- ===== S4.Def_RP_EtSheaves_PullTens =====
section

/-!
# S4-EtSheaves, part 27: pullback is monoidal along every morphism

For any `f : X ⟶ Y` and etale sheaves `F G` on `Y`: `f^*(F ⊗ G) ≅ f^*F ⊗ f^*G` (`pullTensIsoGen`),
and the `Core` form `IsEt.pullTensAny`.

Route: the comparison map `δ : f^*(F ⊗ G) ⟶ f^*F ⊗ f^*G` (`pullTensMap`) is the adjoint transpose of
`γ : F ⊗ G ⟶ f_*(f^*F ⊗ f^*G)` (`tensUnit`: sheafified `η_F ⊗ η_G`). It is an isomorphism on stalks:
the base-change map `ρ_A : (f_*A)_{s ≫ f} ⟶ A_s` (`pushFib`, on germs `A(V ×_Y X)` at `b`) satisfies
`β_F = ψ(η_F) ≫ ρ_{f^*F}` for Mathlib's stalk isomorphism `β = sheafFiberComapIso` (`comapIso_hom_app`),
and `ψ(γ) ≫ ρ` is computed on germs of `z₁ ⊗ z₂` (`fib_tensUnitPre`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Gen

variable (Λ : Type u) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X)

theorem skyUnit_hom_π (A : EtSh Λ X) (U : X.Etale) (x : s.point.fiber.obj U) :
    (s.point.skyscraperSheafAdjunction.unit.app A).hom.app (op U) ≫
        Pi.π (fun _ : s.point.fiber.obj U => s.point.sheafFiber.obj A) x =
      s.point.toPresheafFiber U x A.obj := by
  erw [← Adjunction.homEquiv_id, Point.skyscraperSheafAdjunction_homEquiv_apply_hom,
    Point.skyscraperPresheafHomEquiv_app_π, Category.comp_id]
  rfl

end Gen

namespace IsEt

end IsEt

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtPBC_A_BCMap =====
section

/-!
# S4-EtPBC-A, L1d: the data of the base change map at a geometric point

For `g : P ⟶ S` and a geometric point `s : Spec Ω ⟶ S`: the fibre `fib g s = P ×_S Spec Ω` with
`fibι : fib g s ⟶ P`; the cofiltered category `Nbhd s` of etale neighbourhoods `(V, v)` of `s`
(`s.point.fiber.Elements`); the system `nbhdSys : (V, v) ↦ Λ[g⁻¹ V]`; and the maps
`bcUnit j : Λ_{P_s} ⟶ ι^* Λ[g⁻¹ V]` (the global section of `ι^* Λ[g⁻¹ V]` obtained from the unit of `ι^* ⊣ ι_*`
restricted along the section `nbhdSec j : P_s ⟶ ι⁻¹(g⁻¹ V)` given by `v`). **`bcUnit_comp`**: they are compatible
with the transition maps, as required by the δ-lemma `Delta.injAt_all`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves

universe u

section Free

end Free

section OfSec

end OfSec

variable (Λ : Type u) [CommRing Λ] {P S : Scheme.{u}} (g : P ⟶ S) (s : GeomPt S)

/-- The etale neighbourhoods `(V, v)` of `s`. -/
abbrev Nbhd := s.point.fiber.Elements

theorem nbhd_w (j : Nbhd s) : j.2.left ≫ j.1.hom = s.pt := Over.w j.2

section EtPull

end EtPull

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_A_Inj0e =====
section

/-!
# S4-EtPBC-A, G1d part 2: the shrunken neighbourhood `goodNbhd` and `goodHom` (`res0_eq_zero` is in `Inj0d1`)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech

universe u

variable (Λ : Type u) [CommRing Λ] {P S : Scheme.{u}} (g : P ⟶ S) (s : GeomPt S)

theorem liftOf_elementsMk_left' {X : Scheme.{u}} (t : GeomPt X) (V : X.Etale)
    (x : CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget X).obj V) :
    (t.liftOf (t.point.fiber.elementsMk V x).2).left = x.left := rfl

theorem liftOf_map_left' {X : Scheme.{u}} (t : GeomPt X) {V W : X.Etale} (m : V ⟶ W) (x : t.point.fiber.obj V) :
    (t.liftOf (t.point.fiber.map m x)).left = (t.liftOf x).left ≫ m.left := rfl

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_A_NbExt2 =====
section

/-!
# S4-EtPBC-A, M2 F8a: extending a clopen of `Y_s` to an etale neighbourhood

* `ysj_map`: `ysj j' ≫ (restriction along a : j' ⟶ j) = ysj j`;
* `etale_hV`, `nbR` (the neighbourhood `Spec R' ⟶ V ⟶ S` through `x'`), `nbRHom : nbR ⟶ j`;
* **`exists_clopen_nbhd`**: for an affine noetherian neighbourhood `j` and a clopen `O ⊆ Y_s` there is an affine
  noetherian `j' ⟶ j` and a clopen `C ⊆ Y_{j'}` with `ysj j' ⁻¹' C = O`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Map

end Map

/-- The point of a neighbourhood, typed over `j.1.left`. -/
def nbv {S : Scheme.{u}} (s : GeomPt S) (j : Nbhd s) : Spec (CommRingCat.of s.Ω) ⟶ j.1.left := j.2.left

/-- The structure map of a neighbourhood, typed from `j.1.left`. -/
def nbh {S : Scheme.{u}} (s : GeomPt S) (j : Nbhd s) : j.1.left ⟶ S := j.1.hom

theorem nbv_w {S : Scheme.{u}} (s : GeomPt S) (j : Nbhd s) : nbv s j ≫ nbh s j = s.pt := nbhd_w s j

section Nbhd

end Nbhd

end RamanujanPetersson.EtPBC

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

/-- The points of the `W j` over `x̄`. -/
abbrev FibPts (x : P) {J : Type u} (W : J → P.Etale) : Type u := Σ j, (geomPtAt x).point.fiber.obj (W j)

section Prd

variable (W T : P.Etale)

variable {W T}

theorem liftOf_map {V V' : P.Etale} (g : V ⟶ V') (y : P) (b : (geomPtAt y).point.fiber.obj V) :
    ((geomPtAt y).liftOf ((geomPtAt y).point.fiber.map g b)).left = ((geomPtAt y).liftOf b).left ≫ g.left := rfl

end Prd

end RamanujanPetersson.EtPBC.GenGeo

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.GenGeo

universe u

variable {P : Scheme.{u}}

theorem exists_common (x : P) {Z T : P.Etale} (z : (geomPtAt x).point.fiber.obj Z)
    (t : (geomPtAt x).point.fiber.obj T) :
    ∃ (M : P.Etale) (m : (geomPtAt x).point.fiber.obj M) (d : M ⟶ Z) (e : M ⟶ T),
      (geomPtAt x).point.fiber.map d m = z ∧ (geomPtAt x).point.fiber.map e m = t :=
  ⟨_, _, (IsCofiltered.minToLeft (C := (geomPtAt x).point.fiber.Elements) ⟨Z, z⟩ ⟨T, t⟩).1,
    (IsCofiltered.minToRight (C := (geomPtAt x).point.fiber.Elements) ⟨Z, z⟩ ⟨T, t⟩).1,
    (IsCofiltered.minToLeft (C := (geomPtAt x).point.fiber.Elements) ⟨Z, z⟩ ⟨T, t⟩).2,
    (IsCofiltered.minToRight (C := (geomPtAt x).point.fiber.Elements) ⟨Z, z⟩ ⟨T, t⟩).2⟩

section Sheet

end Sheet

section Lift

end Lift

end RamanujanPetersson.EtPBC.EtShap

end

end


