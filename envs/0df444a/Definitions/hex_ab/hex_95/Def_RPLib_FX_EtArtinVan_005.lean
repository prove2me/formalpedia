-- Prove2me | Definitions.hex_ab.hex_95.Def_RPLib_FX_EtArtinVan_005
-- name    : RPLib_FX_EtArtinVan_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:39:28.354613+00:00
-- url     : https://prove2.me/theorems/ab953ce9-64de-5ba8-94b1-059c6b559149
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 005
-- statement:
--   File 005 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Stalk`: S4-EtSheaves, part 1: etale sheaves of `Λ`-modules, geometric points and stalks
--   * `S4.Def_RP_EtSheaves_Pull`: S4-EtSheaves, part 2: base change of the small etale site and pullback of etale sheaves
--   * `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
--   * `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
--   * `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
--   * `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
--   * `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
--   * `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
--   * `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
--   * `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
--   * `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
--   * `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
--   * `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
--   * `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
--   * `S4.Def_RP_EtCompact_Obs`: S4-EtCompact, part 50: the Galois obstruction of a lift (F5 of plan v5)
--   * `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
--   * `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
--   * `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
--   * `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
--   * `S4.Def_RP_EtSheaves_InertiaFix`: S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`
--   * `S4.Def_RP_EtSheaves_InertiaLift`: S4-EtSheaves, O10c part 2c: lifting an inertia element to the separable closure
--   * `S4.Def_RP_EtSheaves_LocalEx`: S4-EtSheaves, O10f part c1: local existence of sections with prescribed generic germs
--   * `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtSheaves_Plumb`: S4-EtSheaves, O10c part 4: from `IsLisse` to a standard etale chart
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_Supp`: S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)
--   * `S4.Def_RP_EtCompact_KCe`: S4-EtCompact, part 53: the Kummer condition for elements (F7b of plan v5)
--   * `S4.Def_RP_EtCompact_Twist`: S4-EtCompact, part 45: every Galois character is an obstruction (P2 of curve core v4)
--   * `S4.Def_RP_EtCompact_Cop`: S4-EtCompact: finite coproducts of affine etale objects (O8c (B), file C4)
--   * `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
--   * `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
--   * `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
--   * `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
--   * `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
--   * `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
--   * `S4.Def_RP_EtCompact_KumDec`: S4-EtCompact, part 46: every finite-image Galois character is a sum of Kummer characters (F3 of plan v5)
--   * `S4.Def_RP_EtCompact_KumForm`: S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)
--   * `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
--   * `S4.Def_RP_EtCompact_GPtIso`: S4-EtCompact, B1d: isomorphic geometric points, and the generic point through `g`
--   * `S4.Def_RP_EtCompact_Shrink`: S4-EtCompact: shrinking a neighbourhood of a germ (O8c (B), file C6c1)
--   * `S4.Def_RP_EtCompact_Step`: S4-EtCompact, part 59: the local step at a point (F7e4 of plan v5)
--   * `S4.Def_RP_EtPBC_A_Inj0e`: S4-EtPBC-A, G1d part 2: the shrunken neighbourhood `goodNbhd` and `goodHom` (`res0_eq_zero` is in `Inj0d1`)
--   * `S4.Def_RP_EtPBC_A_EAlg`: S4-EtPBC-A, M4(E), ALG: maps out of a finitely generated sheaf via relations between germs
--   * `S4.Def_RP_EtPBC_A_O2Fl`: S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero
--   * `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_34.hex_a9.Def_RPLib_FX_GOSC_02
import Definitions.hex_4c.hex_48.Def_RPLib_FX_EtArtinVan_003
import Definitions.hex_7b.hex_32.Def_RPLib_FX_EtArtinVan_004

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 005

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
* `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
* `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
* `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
* `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
* `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
* `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
* `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
* `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
* `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
* `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
* `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
* `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
* `S4.Def_RP_EtCompact_Obs`: S4-EtCompact, part 50: the Galois obstruction of a lift (F5 of plan v5)
* `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
* `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
* `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
* `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
* `S4.Def_RP_EtSheaves_InertiaFix`: S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`
* `S4.Def_RP_EtSheaves_InertiaLift`: S4-EtSheaves, O10c part 2c: lifting an inertia element to the separable closure
* `S4.Def_RP_EtSheaves_LocalEx`: S4-EtSheaves, O10f part c1: local existence of sections with prescribed generic germs
* `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtSheaves_Plumb`: S4-EtSheaves, O10c part 4: from `IsLisse` to a standard etale chart
* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_Supp`: S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)
* `S4.Def_RP_EtCompact_KCe`: S4-EtCompact, part 53: the Kummer condition for elements (F7b of plan v5)
* `S4.Def_RP_EtCompact_Twist`: S4-EtCompact, part 45: every Galois character is an obstruction (P2 of curve core v4)
* `S4.Def_RP_EtCompact_Cop`: S4-EtCompact: finite coproducts of affine etale objects (O8c (B), file C4)
* `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
* `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
* `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
* `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
* `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
* `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
* `S4.Def_RP_EtCompact_KumDec`: S4-EtCompact, part 46: every finite-image Galois character is a sum of Kummer characters (F3 of plan v5)
* `S4.Def_RP_EtCompact_KumForm`: S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)
* `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
* `S4.Def_RP_EtCompact_GPtIso`: S4-EtCompact, B1d: isomorphic geometric points, and the generic point through `g`
* `S4.Def_RP_EtCompact_Shrink`: S4-EtCompact: shrinking a neighbourhood of a germ (O8c (B), file C6c1)
* `S4.Def_RP_EtCompact_Step`: S4-EtCompact, part 59: the local step at a point (F7e4 of plan v5)
* `S4.Def_RP_EtPBC_A_Inj0e`: S4-EtPBC-A, G1d part 2: the shrunken neighbourhood `goodNbhd` and `goodHom` (`res0_eq_zero` is in `Inj0d1`)
* `S4.Def_RP_EtPBC_A_EAlg`: S4-EtPBC-A, M4(E), ALG: maps out of a finitely generated sheaf via relations between germs
* `S4.Def_RP_EtPBC_A_O2Fl`: S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero
* `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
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

/-- Morphisms of etale sheaves are determined by their stalks. -/
theorem hom_ext_stalk {F G : EtSh Λ X} {φ ψ : F ⟶ G}
    (h : ∀ x : X, ((geomPtAt x).stalkF Λ).map φ = ((geomPtAt x).stalkF Λ).map ψ) : φ = ψ := by
  refine ((conservative X).jointlyFaithful (ModuleCat.{u} Λ)).map_injective ?_
  rintro ⟨Φ, hΦ⟩
  cases hΦ with
  | mk x => exact h x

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

instance : RepresentablyFlat (etPull f) := flat_of_preservesFiniteLimits _

theorem etPull_coverPreserving :
    CoverPreserving Y.smallEtaleTopology X.smallEtaleTopology (etPull f) where
  cover_preserve {V} {R} hR := by
    rw [mem_smallEtale_iff] at hR ⊢
    intro z
    obtain ⟨W, g, w, hg, hw⟩ := hR (pullback.fst V.hom f z)
    obtain ⟨t, ht⟩ := etPull_exists_preimage f g w z hw
    exact ⟨_, (etPull f).map g, t, R.image_mem_functorPushforward (etPull f) hg, ht⟩

section Sheaves

end Sheaves

section Stalks

/-- The fibre functor of `s ≫ f` is the fibre functor of `s` composed with base change. -/
def fiberMapIso (s : GeomPt X) :
    (s.map f).point.fiber ≅ etPull f ⋙ s.point.fiber :=
  Functor.isoWhiskerLeft (Scheme.Etale.forget Y)
      ((Adjunction.compCoyonedaIso (CategoryTheory.Over.mapPullbackAdj f)).app
        (op (CategoryTheory.Over.mk s.pt))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etPullForgetIso f).symm _ ≪≫ Functor.associator _ _ _

instance (s : GeomPt X) : InitiallySmall.{u} (etPull f ⋙ s.point.fiber).Elements := by
  let e : (s.map f).point.fiber.Elements ≌ (etPull f ⋙ s.point.fiber).Elements :=
    (CategoryOfElements.structuredArrowEquivalence _).trans
      ((StructuredArrow.mapNatIso (fiberMapIso f s)).trans
        (CategoryOfElements.structuredArrowEquivalence _).symm)
  have : InitiallySmall.{u} (s.map f).point.fiber.Elements := (s.map f).point.initiallySmall
  exact initiallySmall_of_initial_of_initiallySmall e.functor

end Stalks

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Const =====
section

/-!
# S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves

`constSh Λ X M` is the constant sheaf with value `M` (Mathlib's `constantSheaf`: sheafification of the
constant presheaf), `unitSh Λ X = Λ_X`. Its stalk at every geometric point is `M` (`constStalkIso`), and
`f^*` of a constant sheaf is constant (`pullConstIso`: both are left adjoint to global sections).
`F` is locally constant (`IsLocConst`) if every point of `X` is in the image of an etale `U → X` with
`F|_U` constant; lisse (`IsLisse`, = locally constant constructible) if moreover the values are finite
`Λ`-modules. A lisse sheaf has finite stalks, and conversely a locally constant sheaf with finite stalks
is lisse (`isLisse_iff`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

attribute [local instance] IsFiltered.isConnected in
/-- **Stalks of a constant sheaf**: `(M_X)_s ≅ M` at every geometric point `s`. -/
def constStalkIso {X : Scheme.{u}} (s : GeomPt X) (M : ModuleCat.{u} Λ) :
    (s.stalkF Λ).obj (constSh Λ X M) ≅ M :=
  (s.point.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).app ((Functor.const _).obj M) ≪≫
    IsColimit.coconePointUniqueUpToIso
      (s.point.isColimitPresheafFiberCocone ((Functor.const X.Etaleᵒᵖ).obj M))
      (isColimitConstCocone _ M)

section PullConst

end PullConst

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

instance : (etComp g).IsContinuous U.smallEtaleTopology X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (etComp_compatiblePreserving g) (etComp_coverPreserving g)

variable (Λ : Type u) [CommRing Λ]

/-- Restriction of etale sheaves along an etale `g`: `(res g F)(W) = F(W → U → X)`. -/
abbrev res : EtSh Λ X ⥤ EtSh Λ U :=
  (etComp g).sheafPushforwardContinuous (ModuleCat.{u} Λ) U.smallEtaleTopology X.smallEtaleTopology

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

end Pair

section Trace

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
  [MulSemiringAction G B] [IsGaloisGroup G A B]

theorem algebraMap_trA (b : B) : algebraMap A B (trA A G b) = ∑ σ : G, σ • b :=
  (Algebra.IsInvariant.isInvariant (A := A) (G := G) (∑ σ : G, σ • b) fun τ => smul_sum_smul G τ b).choose_spec

variable [FaithfulSMul A B]

/-- The trace as an `A`-linear map `B → A`. -/
def trL : B →ₗ[A] A where
  toFun := trA A G
  map_add' b c := FaithfulSMul.algebraMap_injective A B (by
    simp only [map_add, algebraMap_trA, smul_add, Finset.sum_add_distrib])
  map_smul' a b := FaithfulSMul.algebraMap_injective A B (by
    rw [algebraMap_trA, RingHom.id_apply, smul_eq_mul, map_mul, algebraMap_trA, ← Algebra.smul_def,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => smul_comm σ a b)

end Trace

section Torsor

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

variable {A G} [Fintype G] {n : ℕ} {x y : Fin n → B}

variable [IsGaloisGroup G A B] [FaithfulSMul A B]

omit [IsGaloisGroup G A B] [FaithfulSMul A B] in
theorem phi_surjective (h : CHR G x y) : Function.Surjective (phi A G (B := B)) := by
  intro f
  refine ⟨∑ τ : G, (f τ ⊗ₜ[A] (1 : B)) * ∑ i, x i ⊗ₜ[A] (τ⁻¹ • y i), funext fun σ => ?_⟩
  simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, phi_tmul, smul_one, mul_one, smul_smul]
  rw [Finset.sum_eq_single σ (fun τ _ hτ => by
      rw [h.ne _ (fun h' => hτ (mul_inv_eq_one.mp h').symm), mul_zero])
    (fun h1 => absurd (Finset.mem_univ _) h1)]
  rw [mul_inv_cancel]
  simp only [one_smul, h.one, mul_one]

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

-- ===== S4.Def_RP_EtSheaves_TorSec =====
section

/-!
# S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover

For a Galois cover `C : GalCover A`, `π : Y = Spec B → X = Spec A` and `T` etale over `Y`, the maps
`ι σ : T → T ×_X Y`, `t ↦ (t, σ_Y t)` (`σ ∈ G`, `σ_Y = Spec σ`) cover `T ×_X Y` by pairwise disjoint sections, so for
every etale sheaf `F` on `X`, restriction is a bijection `F(T ×_X Y) ≅ Π_G F(T)` (`secEquiv`).

* `existsUnique_glue`: gluing for sheaves of modules along a covering family of arrows.
* `exists_eq_comp`: two maps `B → K` to a field that agree on `A` differ by some `σ ∈ G` (from `B ⊗_A B ≅ Π_G B`).
* `eq_of_comp_eq`: `φ ∘ σ = φ ∘ τ` for `φ : B → K` forces `σ = τ` (trivial inertia).
* `sec_cover`, `isEmpty_of_sec`, `existsUnique_sec`, `secEquiv`, `sec_naturality`, `pr_surjective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section Glue

universe u

end Glue

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

variable {C}

/-- The section `ι σ : T → T ×_X Y`, `t ↦ (t, σ_Y t)`, on schemes. -/
def secL (T : (SY C).Etale) (σ : C.G) : T.left ⟶ tpL T :=
  pullback.lift (𝟙 T.left) (T.hom ≫ act C σ) (by simp)

@[reassoc (attr := simp)]
theorem secL_fst (T : (SY C).Etale) (σ : C.G) :
    secL T σ ≫ pullback.fst (T.hom ≫ pr C) (pr C) = 𝟙 T.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem secL_snd (T : (SY C).Etale) (σ : C.G) :
    secL T σ ≫ pullback.snd (T.hom ≫ pr C) (pr C) = T.hom ≫ act C σ :=
  pullback.lift_snd _ _ _

variable (Λ : Type) [CommRing Λ]

/-- The sections are natural in `T` (scheme form). -/
theorem secL_naturality {T' T : (SY C).Etale} (h : T' ⟶ T) (σ : C.G) :
    secL T' σ ≫ pullback.lift (pullback.fst (T'.hom ≫ pr C) (pr C) ≫ h.left) (pullback.snd _ _) (by
      rw [Category.assoc, ← Category.assoc h.left, MorphismProperty.Over.w h]
      exact pullback.condition) = h.left ≫ secL T σ := by
  refine pullback.hom_ext (f := T.hom ≫ pr C) (g := pr C) ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, secL_fst_assoc, Category.assoc, secL_fst,
      Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, secL_snd, Category.assoc, secL_snd, ← Category.assoc,
      MorphismProperty.Over.w h]

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_FV =====
section

/-!
# S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group

* `eqSh S a b`: for an etale sheaf `S` and families `a b : ι → (S ⟶ S)`, the subsheaf of sections `s` with
  `a i s = b i s` for all `i` (glued in `S`, membership by separatedness: `existsUnique_glueS`, `sep_eq`).
* For a Galois cover `C : GalCover A` (`π : Y = Spec B → X = Spec A`) and a representation `ρ` of `G` on `V`:
  `G` acts on `U ×_X Y` over `X` by `1 × σ_Y` (`tE`, natural in `U`), hence on `SV : U ↦ V_X(U ×_X Y)` (`aS`), and on
  values by `ρ(σ⁻¹)` (`th`, `bS`). `FV C Λ V ρ := eqSh (SV C Λ V) (aS C Λ V) (bS C Λ V ρ)`.
* `sec_tE`: `ι τ ≫ (1 × σ_Y) = ι (τ σ)`; `mem_FV_iff`: for `T` etale over `Y`, a section `s` of `V_X` over `T ×_X Y`
  lies in `F_V(T)` iff `s(τσ) = ρ(σ⁻¹) s(τ)` for all `σ τ`, where `s(τ)` is the restriction of `s` along `ι τ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section EqSh

universe u

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}}

variable (S : EtSh Λ Z) {ι : Type*} (a b : ι → (S ⟶ S))

theorem mem_eqSecSub {U : Z.Etale} (s : S.obj.obj (op U)) :
    s ∈ eqSecSub S a b U ↔ ∀ i, ((a i).hom.app (op U)).hom s = ((b i).hom.app (op U)).hom s := Iff.rfl

/-- Restriction of such sections. -/
def eqSecRes {U V : Z.Etale} (f : V ⟶ U) : eqSecSub S a b U →ₗ[Λ] eqSecSub S a b V where
  toFun s := ⟨(S.obj.map f.op).hom s.1, (mem_eqSecSub S a b _).2 fun i => by
    rw [app_map (a i) f, app_map (b i) f, (mem_eqSecSub S a b _).1 s.2 i]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The presheaf of such sections. -/
def eqPre : Z.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj U := ModuleCat.of Λ (eqSecSub S a b U.unop)
  map f := ModuleCat.ofHom (eqSecRes S a b f.unop)
  map_id U := ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext (by
    change (S.obj.map (𝟙 U)).hom s.1 = s.1
    rw [CategoryTheory.Functor.map_id]
    rfl))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext (by
    change (S.obj.map (f ≫ g)).hom s.1 = (S.obj.map g).hom ((S.obj.map f).hom s.1)
    rw [CategoryTheory.Functor.map_comp]
    rfl))

end EqSh

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- `1 × σ_Y` on `U ×_X Y`, as a scheme map. -/
def tL (σ : C.G) (U : (SX A).Etale) : pullback U.hom (pr C) ⟶ pullback U.hom (pr C) :=
  pullback.lift (pullback.fst U.hom (pr C)) (pullback.snd U.hom (pr C) ≫ act C σ)
    (by rw [Category.assoc, act_pr]; exact pullback.condition)

@[reassoc (attr := simp)]
theorem tL_fst (σ : C.G) (U : (SX A).Etale) :
    tL C σ U ≫ pullback.fst U.hom (pr C) = pullback.fst U.hom (pr C) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem tL_snd (σ : C.G) (U : (SX A).Etale) :
    tL C σ U ≫ pullback.snd U.hom (pr C) = pullback.snd U.hom (pr C) ≫ act C σ :=
  pullback.lift_snd _ _ _

/-- The scheme map of `U ×_X Y ⟶ U' ×_X Y` induced by `f : U ⟶ U'`. -/
def mL {U U' : (SX A).Etale} (f : U ⟶ U') : pullback U.hom (pr C) ⟶ pullback U'.hom (pr C) :=
  pullback.lift (pullback.fst U.hom (pr C) ≫ f.left) (pullback.snd U.hom (pr C)) (by
    rw [Category.assoc, MorphismProperty.Over.w f]
    exact pullback.condition)

theorem tL_naturality {U U' : (SX A).Etale} (f : U ⟶ U') (σ : C.G) :
    mL C f ≫ tL C σ U' = tL C σ U ≫ mL C f := by
  refine pullback.hom_ext (f := U'.hom) (g := pr C) ?_ ?_
  · calc (mL C f ≫ tL C σ U') ≫ pullback.fst U'.hom (pr C) = mL C f ≫ pullback.fst U'.hom (pr C) := by
          rw [Category.assoc, tL_fst]
      _ = pullback.fst U.hom (pr C) ≫ f.left := pullback.lift_fst _ _ _
      _ = tL C σ U ≫ pullback.fst U.hom (pr C) ≫ f.left := by rw [tL_fst_assoc]
      _ = (tL C σ U ≫ mL C f) ≫ pullback.fst U'.hom (pr C) := by
          rw [Category.assoc]
          exact congrArg (tL C σ U ≫ ·) (pullback.lift_fst _ _ _).symm
  · calc (mL C f ≫ tL C σ U') ≫ pullback.snd U'.hom (pr C)
        = mL C f ≫ pullback.snd U'.hom (pr C) ≫ act C σ := by rw [Category.assoc, tL_snd]
      _ = pullback.snd U.hom (pr C) ≫ act C σ := by
          rw [← Category.assoc]
          exact congrArg (· ≫ act C σ) (pullback.lift_snd _ _ _)
      _ = tL C σ U ≫ pullback.snd U.hom (pr C) := (tL_snd C σ U).symm
      _ = (tL C σ U ≫ mL C f) ≫ pullback.snd U'.hom (pr C) := by
          rw [Category.assoc]
          exact congrArg (tL C σ U ≫ ·) (pullback.lift_snd _ _ _).symm

variable (Λ : Type) [CommRing Λ] (V : Type) [AddCommGroup V] [Module Λ V]

variable {V} (ρ : Representation Λ C.G V)

theorem th_comp (σ τ : C.G) : th C Λ ρ τ ≫ th C Λ ρ σ = th C Λ ρ (τ * σ) := by
  have h : ModuleCat.ofHom (ρ τ⁻¹) ≫ ModuleCat.ofHom (ρ σ⁻¹) = ModuleCat.ofHom (ρ (τ * σ)⁻¹) := by
    ext v
    simp [mul_inv_rev]
  unfold th
  rw [← CategoryTheory.Functor.map_comp, h]

theorem th_one : th C Λ ρ 1 = 𝟙 _ := by
  have h : ModuleCat.ofHom (ρ (1 : C.G)⁻¹) = 𝟙 (ModuleCat.of Λ V) := by
    ext v
    simp
  unfold th
  rw [h, CategoryTheory.Functor.map_id]

theorem th_app_comp (σ τ : C.G) (U : ((SX A).Etale)ᵒᵖ) (v : (VX A Λ V).obj.obj U) :
    ((th C Λ ρ σ).hom.app U).hom (((th C Λ ρ τ).hom.app U).hom v) = ((th C Λ ρ (τ * σ)).hom.app U).hom v := by
  rw [← th_comp]
  rfl

theorem th_app_one (U : ((SX A).Etale)ᵒᵖ) (v : (VX A Λ V).obj.obj U) :
    ((th C Λ ρ 1).hom.app U).hom v = v := by
  rw [th_one]
  rfl

variable {C}

theorem secL_tL (T : (SY C).Etale) (σ τ : C.G) :
    secL T τ ≫ pullback.lift (pullback.fst (T.hom ≫ pr C) (pr C))
      (pullback.snd (T.hom ≫ pr C) (pr C) ≫ act C σ) (by rw [Category.assoc, act_pr]; exact pullback.condition) =
      secL T (τ * σ) := by
  refine pullback.hom_ext (f := T.hom ≫ pr C) (g := pr C) ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, secL_fst, secL_fst]
  · rw [Category.assoc, pullback.lift_snd, secL_snd_assoc, secL_snd, act_mul]

end TorSec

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

attribute [local instance] IsFiltered.isConnected in
/-- `M → M_X(V) → (M_X)_s` (germ at any fibre element) is `constStalkIso⁻¹`. -/
theorem constUnit_germ {X : Scheme.{u}} (s : GeomPt X) (M : ModuleCat.{u} Λ) (V : X.Etale)
    (a : s.point.fiber.obj V) :
    constUnit M V ≫ s.point.toPresheafFiber V a (constSh Λ X M).obj = (constStalkIso Λ s M).inv := by
  have h1 := IsColimit.comp_coconePointUniqueUpToIso_inv
    (s.point.isColimitPresheafFiberCocone ((Functor.const X.Etaleᵒᵖ).obj M))
    (isColimitConstCocone _ M) (op (Functor.elementsMk s.point.fiber V a))
  have h2 : (IsColimit.coconePointUniqueUpToIso
      (s.point.isColimitPresheafFiberCocone ((Functor.const X.Etaleᵒᵖ).obj M))
      (isColimitConstCocone _ M)).inv = s.point.toPresheafFiber V a (constPre M) :=
    (Category.id_comp _).symm.trans h1
  rw [constStalkIso, Iso.trans_inv, h2]
  change _ = s.point.toPresheafFiber V a (constPre M) ≫
    s.point.presheafFiber.map (toSheafify X.smallEtaleTopology (constPre M))
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

namespace GeomPt

end GeomPt

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_StalkFV =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`

For a geometric point `t` of `Y = Spec B`, the stalk of `F_V` at `t ≫ π` is `V` (`stalkFV`: restriction to `Y`
(`resFibIso`), `F_V|_Y ≅ V_X|_Y` (`resIso`), constant stalks). Its inverse sends `v` to the germ of the section
`unitFV v` of `F_V` over `Y` (`stalkFV_inv`). The element `g ∈ G` acting on `Y` over `X` moves `unitFV v` to
`unitFV (ρ g v)` (`map_actE_unitFV`), so an automorphism `τ` of `Spec Ω` over `X` with `τ ≫ t = t ≫ g_Y` acts on the
stalk by `ρ g` (`stalkAut_stalkFV_inv`). Every such `τ` determines a unique `g` (`existsUnique_act`, trivial inertia),
`actOf`, multiplicative in `τ` (`actOf_comp`), and `τ` acts on the stalk by `ρ (actOf τ)` (`stalkAut_stalkFV`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ] {V : Type}
  [AddCommGroup V] [Module Λ V] (ρ : Representation Λ C.G V)

theorem secL_mL (g : C.G) :
    secL (etId (SY C)) 1 ≫ pullback.lift (pullback.fst ((etId (SY C)).hom ≫ pr C) (pr C) ≫ act C g)
      (pullback.snd ((etId (SY C)).hom ≫ pr C) (pr C)) (by
        have h1 : act C g ≫ (etId (SY C)).hom ≫ pr C = (etId (SY C)).hom ≫ pr C := by
          change act C g ≫ 𝟙 _ ≫ pr C = 𝟙 _ ≫ pr C
          rw [Category.id_comp, act_pr]
        exact (Category.assoc _ _ _).trans ((congrArg
          (fun k => pullback.fst ((etId (SY C)).hom ≫ pr C) (pr C) ≫ k) h1).trans pullback.condition)) =
      act C g ≫ secL (etId (SY C)) g⁻¹ := by
  have key : (etId (SY C)).hom ≫ act C 1 = act C g ≫ (etId (SY C)).hom ≫ act C g⁻¹ := by
    change 𝟙 _ ≫ act C 1 = act C g ≫ 𝟙 _ ≫ act C g⁻¹
    rw [Category.id_comp, Category.id_comp, act_mul, mul_inv_cancel]
  refine pullback.hom_ext (f := (etId (SY C)).hom ≫ pr C) (g := pr C) ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (fun k => secL (etId (SY C)) 1 ≫ k)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ act C g) (secL_fst (etId (SY C)) 1)).trans ((Category.id_comp _).trans
      ((Category.comp_id _).symm.trans ((congrArg (fun k => act C g ≫ k) (secL_fst (etId (SY C)) g⁻¹)).symm.trans
      (Category.assoc _ _ _).symm))))))
  · exact (Category.assoc _ _ _).trans ((congrArg (fun k => secL (etId (SY C)) 1 ≫ k)
      (pullback.lift_snd _ _ _)).trans ((secL_snd (etId (SY C)) 1).trans (key.trans
      ((congrArg (fun k => act C g ≫ k) (secL_snd (etId (SY C)) g⁻¹)).symm.trans (Category.assoc _ _ _).symm))))

theorem th_constUnit (σ : C.G) (U : (SX A).Etale) (v : V) :
    ((th C Λ ρ σ).hom.app (op U)).hom ((constUnit (ModuleCat.of Λ V) U).hom v) =
      (constUnit (ModuleCat.of Λ V) U).hom (ρ σ⁻¹ v) :=
  (congrArg (fun η => (η.app (op U)).hom v) (toSheafify_naturality (SX A).smallEtaleTopology
    ((Functor.const ((SX A).Etale)ᵒᵖ).map (ModuleCat.ofHom (ρ σ⁻¹))))).symm

theorem map_constUnit {U U' : (SX A).Etale} (f : U ⟶ U') (w : V) :
    ((VX A Λ V).obj.map f.op).hom ((constUnit (ModuleCat.of Λ V) U').hom w) =
      (constUnit (ModuleCat.of Λ V) U).hom w :=
  (congrArg (fun φ => φ.hom w)
    ((toSheafify (SX A).smallEtaleTopology (constPre (ModuleCat.of Λ V))).naturality f.op)).symm

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_GenBr =====
section

/-!
# S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`

For a field `K` (a fraction field of `A`), a field `κ` with `K → κ`, and a separably closed `Ω/κ`, the maximal
unramified extension `K_U = maxUnram A K` embeds into `Ω` over `K` (`emb`), and restriction along this embedding is a
continuous group homomorphism `toPi1 : Gal(Ω/κ) →* Pi1 A K` (`emb_toPi1`), surjective when `K → κ` is onto
(`toPi1_surjective`), with kernel the automorphisms fixing `emb(K_U)` (`toPi1_eq_one_iff`).

Specialised to the generic point `η = ⊥` of `Spec A` (`κ(η) ≅ K`, `fracIso`), this is the bridge
`genToPi1 : Gal η →* Pi1 A K` from the Galois group acting on stalks at `η̄` (`galRep`) to `GalCover`'s `π₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves

namespace GenBr

section Abstract

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

attribute [local instance] embAlg

theorem embTower : IsScalarTower K (maxUnram A K) Ω :=
  IsScalarTower.of_algebraMap_eq (fun x => ((emb A K Ω).commutes x).symm)

attribute [local instance] embTower

end Abstract

section Generic

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- `K ≅ κ(η)`: both are fraction fields of `A`. -/
def fracIso : K ≃+* genField A :=
  (IsLocalization.algEquiv (nonZeroDivisors A) K (⊥ : Ideal A).ResidueField).toRingEquiv.trans
    (Scheme.Spec.residueFieldIso (CommRingCat.of A) (genPt A)).commRingCatIsoToRingEquiv.symm

end Generic

end GenBr

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_PicDescent_E4 =====
section

/-!
# S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`

For a function field `F / Fq` with full constant field `K = constField Fq F` (`#K = q ^ d`, `d = [K : Fq]`,
`card_constField`), `F` is rebased as a function field over `K` with the same separating element `x`:
* instances `Algebra K[X] F` (`x ↦ xF Fq F`), `Algebra (RatFunc K) F`, the towers, `FunctionField K F`,
  `Algebra.IsSeparable (RatFunc K) F`; `xF_constField : xF K F = xF Fq F`;
* `constField_K : constField K F = ⊥` (`F / K` is geometrically connected),
  `exists_deg_one_K` (F. K. Schmidt over `K`), `finite_Pic0_K`;
so parts A–E apply over `K` with `q ^ d` in place of `q`; the `K`-Frobenius is `π ^ d` (`mem_Lc_K`).
Restated over `K`: `picBarEquivK`, `pic0BarEquivK`, `picBaseEquivK`, `pic0BaseEquivK`, `classNumber_barK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Rebase

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `K(X) → F`, `X ↦ x`. -/
noncomputable instance algebra_ratK : Algebra (RatFunc (constField Fq F)) F :=
  (RatFunc.liftAlgHom (aeval (RR.xF Fq F))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (aeval_xK_injective Fq F))).toRingHom.toAlgebra

theorem hx_K : algebraMap F F (RR.xF Fq F) = RR.xF (constField Fq F) F :=
  (xF_constField Fq F).symm

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_ExtAdj =====
section

/-!
# S4-EtCompact, part 1: `Ext` along an adjunction

For an adjunction `L ⊣ R` between abelian categories with `R` exact and `L` preserving
monomorphisms (so `R` preserves injective objects), the map
`e ↦ mk₀ (η_A) ∘ R(e) : Ext (L A) B n → Ext A (R B) n` is bijective.
Proof: induction on `n` with injective presentations of `B`, as in
`Functor.mapExt_bijective_of_preservesInjectiveObjects`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
variable [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

theorem extAdjMap_mk₀ (A : C) (B : D) (f : L.obj A ⟶ B) :
    extAdjMap adj A B 0 (Ext.mk₀ f) = Ext.mk₀ (adj.homEquiv A B f) := by
  rw [extAdjMap_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_unit]

theorem extAdjMap_zero_bijective (A : C) (B : D) : Function.Bijective (extAdjMap adj A B 0) := by
  have h : (extAdjMap adj A B 0 : Ext (L.obj A) B 0 → Ext A (R.obj B) 0) =
      Ext.mk₀ ∘ adj.homEquiv A B ∘ Ext.homEquiv₀ := by
    funext x
    obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective (L.obj A) B).2 x
    simp only [Function.comp_apply, extAdjMap_mk₀]
    congr 2
    exact (Ext.homEquiv₀.apply_symm_apply y).symm
  rw [h]
  exact (Ext.mk₀_bijective _ _).comp ((adj.homEquiv A B).bijective.comp Ext.homEquiv₀.bijective)

theorem extAdjMap_comp_mk₀ (A : C) {B B' : D} (g : B ⟶ B') {n : ℕ} (x : Ext (L.obj A) B n) :
    extAdjMap adj A B' n (x.comp (Ext.mk₀ g) (add_zero n)) =
      (extAdjMap adj A B n x).comp (Ext.mk₀ (R.map g)) (add_zero n) := by
  simp only [extAdjMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by simp)]

theorem extAdjMap_comp_extClass (A : C) {S : ShortComplex D} (hS : S.ShortExact) {n : ℕ}
    (x : Ext (L.obj A) S.X₃ n) :
    extAdjMap adj A S.X₁ (n + 1) (x.comp hS.extClass rfl) =
      (extAdjMap adj A S.X₃ n x).comp (hS.map_of_exact R).extClass rfl := by
  simp only [extAdjMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)).symm

end RamanujanPetersson.EtCompact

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

section Pull

end Pull

section Closed

end Closed

section Open

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

instance res_additive : (res j Λ).Additive where
  map_add {_ _ _ _} := Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl))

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

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)]

variable (E : IntermediateField (X.residueField x0) (SeparableClosure (X.residueField x0)))
  [FiniteDimensional (X.residueField x0) E]

/-- The etale `X`-scheme `Spec E` of a finite subextension `E` of `Ω/κ(x0)`. -/
def specObj : X.Etale :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x0) E)) ≫
    X.fromSpecResidueField x0) (etale_specObj x0 E)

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

variable {U : Scheme.{u}} (g : X ⟶ U) (V : U.Etale) {B : CommRingCat.{u}} (e : V.left ⟶ Spec B)

theorem map_phi (a : (geomPtAt x).point.fiber.obj ((etPull g).obj V)) :
    Spec.map (phi x g V e a) = ((geomPtAt x).liftOf a).left ≫ pullback.fst V.hom g ≫ e :=
  Spec.map_preimage _

end Phi

end RamanujanPetersson.EtCompact.FibPt

end

end

-- ===== S4.Def_RP_EtCompact_GenFrac =====
section

/-!
# S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)

`A` a domain, `η` the generic point of `U = Spec A`, `Y = Spec κ(η)` with its point `x0 = ptOf η`,
`g : Y ⟶ U` (`= SgUnit.gη A`), `κ0 = κ(x0)`, `Ω = κ0^sep`.

* `botIso A : (⊥ : Ideal A).ResidueField ≃+* κ0`; instances `Algebra A κ0`, **`IsFractionRing A κ0`**,
  `Algebra A Ω`, `IsScalarTower A κ0 Ω`;
* `map_ptResidueIso_hom`, **`map_algebraMap`**: `Spec (A → κ0) = (Y → κ(x0)) ≫ g`;
* **`preimage_pt`**: the ring map of `x̄ ≫ g : Spec Ω → U` is `algebraMap A Ω`;
* **`phiA A V e he a : B →ₐ[A] Ω`**: `FibPt.phi` at a fibre point of `g^* V` as an `A`-algebra map.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFrac

open RamanujanPetersson.EtSheaves

variable (A : Type) [CommRing A] [IsDomain A]

/-- `κ(x0)`. -/
abbrev κ0 : CommRingCat.{0} := (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))).residueField (x0 A)

/-- `(⊥ : Ideal A).ResidueField ≅ κ(x0)`. -/
def botIso : (⊥ : Ideal A).ResidueField ≃+* κ0 A :=
  ((Scheme.Spec.residueFieldIso (CommRingCat.of A) (GenBr.genPt A)).symm ≪≫
    ptResidueIso (GenBr.genPt A)).commRingCatIsoToRingEquiv

instance algK : Algebra A (κ0 A) :=
  ((botIso A).toRingHom.comp (algebraMap A (⊥ : Ideal A).ResidueField)).toAlgebra

end RamanujanPetersson.EtCompact.GenFrac

end

end

-- ===== S4.Def_RP_EtCompact_Obs =====
section

/-!
# S4-EtCompact, part 50: the Galois obstruction of a lift (F5 of plan v5)

`ρ` a representation of a group `G` on `MI`, `ι : MN → MI` injective with `G` acting trivially on its image,
`m ∈ MI`. For `σ` with `σ m - m ∈ ι(MN)` (e.g. `σ` fixes the image of `m` in `MI / ι(MN)`):

* `obs ρ ι m σ := ι⁻¹(σ m - m)`; `obs_spec`, `adm_of` (from exactness), `obs_mul` (additive on the admissible
  subgroup), `obs_eq_zero_of_fix`, `fix_of_obs_eq_zero`, `obs_add_ι` (independent of the lift `m`), `obs_conj`
  (conjugation by `τ` and `τ m`);
* **`isLocallyConstant_obs`**, **`finite_range_obs`**: for a topological `G`, `m` with an open stabiliser `H` and a
  subgroup `Γ` of admissible elements, `σ ↦ obs m σ` on `Γ` is locally constant, with finite range if `G` is compact.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtCompact.Obs

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G]
  {MN MI MQ : Type*} [AddCommGroup MN] [Module Λ MN] [AddCommGroup MI] [Module Λ MI]
  [AddCommGroup MQ] [Module Λ MQ]
  (ρ : Representation Λ G MI) (ι : MN →ₗ[Λ] MI)

variable {ρ ι}

variable (hι : Function.Injective ι) (hN : ∀ (σ : G) (n : MN), ρ σ (ι n) = ι n)
include hι

theorem obs_eq_of {m : MI} {σ : G} {n : MN} (h : ι n = ρ σ m - m) : obs ρ ι m σ = n :=
  hι ((obs_spec ⟨n, h⟩).trans h.symm)

theorem obs_eq_zero_of_fix {m : MI} {σ : G} (h : ρ σ m = m) : obs ρ ι m σ = 0 :=
  obs_eq_of hι (by rw [map_zero, h, sub_self])

omit hι in
theorem fix_of_obs_eq_zero {m : MI} {σ : G} (h : ∃ n, ι n = ρ σ m - m) (h0 : obs ρ ι m σ = 0) :
    ρ σ m = m := by
  have := obs_spec h
  rw [h0, map_zero] at this
  exact (sub_eq_zero.mp this.symm)

include hN

theorem adm_mul {m : MI} {σ τ : G} (hσ : ∃ n, ι n = ρ σ m - m) (hτ : ∃ n, ι n = ρ τ m - m) :
    ι (obs ρ ι m σ + obs ρ ι m τ) = ρ (σ * τ) m - m := by
  rw [map_add, obs_spec hσ, map_mul, Module.End.mul_apply]
  have h2 : ρ τ m = m + ι (obs ρ ι m τ) := by rw [obs_spec hτ]; abel
  rw [h2, map_add, hN]
  abel

theorem obs_conj {m : MI} {σ : G} (τ : G) (h : ∃ n, ι n = ρ σ m - m) :
    obs ρ ι (ρ τ m) (τ * σ * τ⁻¹) = obs ρ ι m σ :=
  obs_eq_of hι (by
    rw [← hN τ, obs_spec h, map_sub, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      ← Module.End.mul_apply (ρ τ⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])

section Top

end Top

end RamanujanPetersson.EtCompact.Obs

end

end

-- ===== S4.Def_RP_EtCompact_KumEt =====
section

/-!
# S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)

* `kumPoly N u = X^N - C u`, `kumPair hN0 hN hu : StandardEtalePair B` (`g = 1`), `kumEquiv`:
  its ring is `B[T]/(T^N - u)`;
* **`etale_kum`**: `B[T]/(T^N - u)` is étale over `B` when `N` and `u` are units of `B`;
* **`comap_surjective_kum`**: its prime spectrum maps onto that of `B` (free of rank `N`, faithfully flat);
* `root_pow_kum`: `T^N = u`;
* **`exists_mul_eq_unit_mul_pow`** (LF): `B` a noetherian domain, formally unramified and essentially of finite
  type over `A`, `w` a prime of `B` over the principal prime `(π)` of `A`, `π ≠ 0` in `B`: every `a ≠ 0` of `B`
  satisfies `s * a = v * π^n` with `s, v ∉ w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.KumEt

section Kummer

variable {B : Type*} [CommRing B]

/-- The ring of `kumPair` is `B[T]/(T^N - u)`. -/
def kumEquiv {N : ℕ} (hN0 : N ≠ 0) (hN : IsUnit (N : B)) {u : B} (hu : IsUnit u) :
    (kumPair hN0 hN hu).Ring ≃ₐ[B] AdjoinRoot (kumPoly N u) :=
  (kumPair hN0 hN hu).equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnits (AdjoinRoot (kumPair hN0 hN hu).f)
      (Submonoid.powers (AdjoinRoot.mk (kumPair hN0 hN hu).f (kumPair hN0 hN hu).g))
      (S := Localization.Away (AdjoinRoot.mk (kumPair hN0 hN hu).f (kumPair hN0 hN hu).g))
      (by
        rintro _ ⟨n, rfl⟩
        show IsUnit ((AdjoinRoot.mk (kumPoly N u) 1) ^ n)
        rw [map_one, one_pow]
        exact isUnit_one)).restrictScalars B).symm

end Kummer

section LF

end LF

end RamanujanPetersson.EtCompact.KumEt

end

end

-- ===== S4.Def_RP_EtCompact_LT =====
section

/-!
# S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)

`A` a domain, `g = gen A : Spec κ(η) ⟶ Spec A`, `x0` the point of `Spec κ(η)`, `Ω = κ(x0)^sep`.
`ι : Ns ⟶ I`, `p : I ⟶ Q` sheaves on `Spec κ(η)`, exact on stalks with `Gal` acting trivially on `ι(Ns)`.

* `specEt A B`: `Spec B` as an étale `Spec A`-scheme (`B` étale over `A`), `specEtMap h`, `Fib A B` (the fibre of the
  generic geometric point over `g^* Spec B`), `fmap`, `phiB A a : B →ₐ[A] Ω`, `phiB_map`;
* `KC hζ B q u e`: at every fibre point `a`, the germ of `q ∈ Q(g^* Spec B)` lifts to `m ∈ I_x̄` whose obstruction on
  `Stab(a)` is `∑ i, kchar(φ_a(u i)^{1/d}) • e i` (units `u i ∈ Bˣ`);
* **`exists_lift`**: then `q` lifts to `I` on an étale surjective `V' ⟶ Spec B` (Kummer covers adjoining the
  `d`-th roots of the `u i` one at a time; the empty case is `GalLift.exists_lift_of_fixed`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.LT

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer

variable (A : Type) [CommRing A] [IsDomain A]

variable {A}

variable (A)

/-- The fibre of the generic geometric point over `g^* Spec B`. -/
abbrev Fib (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] : Type :=
  (geomPtAt (x0 A)).point.fiber.obj ((etPull (gen A)).obj (specEt A B))

/-- Transport of fibre points along `Spec B' ⟶ Spec B`. -/
def fmap {B B' : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B] [CommRing B'] [Algebra A B']
    [Algebra.Etale A B'] (h : B →ₐ[A] B') (a : Fib A B') : Fib A B :=
  (geomPtAt (x0 A)).point.fiber.map ((etPull (gen A)).map (specEtMap h)) a

section Sheaves

end Sheaves

end RamanujanPetersson.EtCompact.LT

end

end

-- ===== S4.Def_RP_EtSheaves_Unibranch =====
section

/-!
# S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch

Let `B` be an integrally closed domain and `x : S` with `f(x) = 0` for a monic `f : B[X]`,
`f'(x)` a unit, and every `s : S` satisfying `s * u = p(x)` for some unit `u` and `p : B[X]`
(the shape of a standard etale presentation). Then two primes of `S` lying over `(0)` that are
contained in a common prime `𝔮` coincide.

Proof: the minimal polynomials `μᵢ` over `B` of the images of `x` in `S ⧸ 𝔭ᵢ` both divide `f`;
if they differ, they are coprime over `Frac B` (Gauss), so `μ₁ μ₂ ∣ f` in `B[X]` and `f'(x) ∈ 𝔮`,
which is impossible. With `μ₁ = μ₂`, `s ∈ 𝔭ᵢ ↔ μ ∣ p` for the same `p`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtSheaves.Unibranch

variable {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]

variable [IsDomain B] [IsIntegrallyClosed B]

/-- Membership of `p(x)` in a prime over `(0)` is divisibility by the minimal polynomial. -/
theorem mem_iff_minpoly_dvd (𝔭 : Ideal S) [𝔭.IsPrime] (h𝔭 : 𝔭.comap (algebraMap B S) = ⊥)
    (x : S) (f : B[X]) (hf : f.Monic) (hfx : aeval x f = 0) (p : B[X]) :
    aeval x p ∈ 𝔭 ↔ minpoly B (Ideal.Quotient.mk 𝔭 x) ∣ p := by
  have : Module.IsTorsionFree B (S ⧸ 𝔭) := Module.isTorsionFree_iff_faithfulSMul.2
    ((faithfulSMul_iff_algebraMap_injective B (S ⧸ 𝔭)).2 (algebraMap_quot_injective 𝔭 h𝔭))
  have hint := isIntegral_mk 𝔭 x f hf hfx
  constructor
  · intro hp
    apply minpoly.isIntegrallyClosed_dvd hint
    rw [aeval_mk, Ideal.Quotient.eq_zero_iff_mem.2 hp]
  · rintro ⟨q, rfl⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← aeval_mk, aeval_mul, minpoly.aeval, zero_mul]

section Main

end Main

end RamanujanPetersson.EtSheaves.Unibranch

end

end

-- ===== S4.Def_RP_EtSheaves_GenChart =====
section

/-!
# S4-EtSheaves, O10f part d: standard etale charts with one generic point

Let `B` be an integrally closed domain and `S` a standard etale `B`-algebra which is noetherian. For every prime `q` of
`S` there is `f ∉ q` such that `D(f) ⊆ Spec S` contains at most one prime over `(0) ⊆ B` (`exists_away`), i.e.
`Spec S_f` has at most one point over the generic point of `Spec B` (`exists_away_uniq`).

Proof: `S` has finitely many minimal primes; let `f` be a product of elements `f_p ∈ p \ q`, one for each minimal
prime `p ⊄ q`. A prime `p₁` over `(0)` missing `f` contains a minimal prime `p`, which must lie in `q`; `p` is also over
`(0)`, so `p = p₁` by the unibranch property at `p₁`, hence `p₁ ⊆ q`. Two such primes lie in `q` and coincide by the
unibranch property at `q`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtSheaves.GenChart

variable {B S : Type*} [CommRing B] [CommRing S] [Algebra B S] [IsDomain B] [IsIntegrallyClosed B]

theorem sep_notMem (q : Ideal S) [q.IsPrime] (p : Ideal S) : sep q p ∉ q := by
  by_cases h : ¬ p ≤ q
  · exact (sep_mem h).2
  · rw [sep, dif_neg h]
    exact fun h1 => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one q).2 h1)

end RamanujanPetersson.EtSheaves.GenChart

end

end

-- ===== S4.Def_RP_EtSheaves_InertiaFix =====
section

/-!
# S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`

Let `τ : B ≃ₐ[A] B` satisfy `τ b - b ∈ Q` for all `b` (an inertia element at `Q`), and let `𝔮` be a
prime of `S = B ⊗[A] R'` containing `Q ⊗ 1`. Then `τ ⊗ 1` maps `𝔮` to itself. If moreover `B` is an
integrally closed domain and `R'` is standard etale over `A`, a minimal prime `𝔭 ≤ 𝔮` of `S` lies
over `(0)` (flatness) and is fixed by `τ ⊗ 1` (unibranch property, part 1).
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves.InertiaFix

variable {A B R' : Type*} [CommRing A] [CommRing B] [CommRing R'] [Algebra A B] [Algebra A R']

/-- HEADLINE: an inertia element at `Q` fixes every prime of `B ⊗[A] R'` containing `Q ⊗ 1`. -/
theorem comap_tauT_eq (τ : B ≃ₐ[A] B) (Q : Ideal B) (hτ : ∀ b, τ b - b ∈ Q)
    (𝔮 : Ideal (B ⊗[A] R')) (h𝔮 : ∀ b ∈ Q, b ⊗ₜ[A] (1 : R') ∈ 𝔮) :
    𝔮.comap (tauT τ) = 𝔮 := by
  ext s
  have h := sub_mem τ Q hτ 𝔮 h𝔮 s
  rw [Ideal.mem_comap]
  constructor
  · intro hs
    simpa using 𝔮.sub_mem hs h
  · intro hs
    simpa using 𝔮.add_mem h hs

end RamanujanPetersson.EtSheaves.InertiaFix

end

end

-- ===== S4.Def_RP_EtSheaves_InertiaLift =====
section

/-!
# S4-EtSheaves, O10c part 2c: lifting an inertia element to the separable closure

For a prime `𝔭` of `S = B ⊗[A] R'` over `(0)` fixed by `τ ⊗ 1`, the field `E = Frac (S ⧸ 𝔭)` is
separable over `L = Frac B` (it is generated by a simple root of `f`), and `τ ⊗ 1` induces
`τ_E ∈ Aut(E/K)`. Embedding `E` into a separably closed normal `Ω/K` and extending `τ_E` gives
`τ' ∈ Aut(Ω/K)` that fixes the image of `R'` and restricts to `τ` on `L`.
-/

set_option autoImplicit false

open Polynomial TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves.InertiaLift

variable {A K L B R' : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
  [CommRing R'] [Algebra A R']

/-- The field of a branch is separable over `L`: it is generated by a simple root of `f`. -/
theorem isSeparable_frac (𝔭 : Ideal (B ⊗[A] R')) [𝔭.IsPrime] (P0 : StandardEtalePresentation A R')
    (E : Type*) [Field E] [Algebra (B ⊗[A] R' ⧸ 𝔭) E] [IsFractionRing (B ⊗[A] R' ⧸ 𝔭) E]
    [Algebra L E] [Algebra A E] [Algebra B E] [IsScalarTower A (B ⊗[A] R' ⧸ 𝔭) E]
    [IsScalarTower B (B ⊗[A] R' ⧸ 𝔭) E] [IsScalarTower B L E] [IsScalarTower A L E] :
    Algebra.IsSeparable L E := by
  let ρ : R' →ₐ[A] E := (IsScalarTower.toAlgHom A (B ⊗[A] R' ⧸ 𝔭) E).comp
    ((Ideal.Quotient.mkₐ A 𝔭).comp Algebra.TensorProduct.includeRight)
  have hθ : IsSeparable L (ρ P0.x) := by
    apply isSeparable_root (ρ P0.x) (P0.f.map (algebraMap A L))
    · rw [aeval_map_algebraMap L, aeval_algHom_apply, P0.hasMap.1, map_zero]
    · rw [derivative_map, aeval_map_algebraMap L, aeval_algHom_apply]
      exact (P0.hasMap.isUnit_derivative_f.map ρ).ne_zero
  have hpoly : ∀ p : A[X], aeval (ρ P0.x) p ∈ separableClosure L E := by
    intro p
    rw [← aeval_map_algebraMap L]
    exact Algebra.adjoin_le (S := (separableClosure L E).toSubalgebra)
      (Set.singleton_subset_iff.mpr (mem_separableClosure_iff.mpr hθ))
      (aeval_mem_adjoin_singleton L (ρ P0.x))
  have hρ : ∀ r, ρ r ∈ separableClosure L E := by
    intro r
    obtain ⟨p, n, e⟩ := P0.exists_mul_aeval_x_g_pow_eq_aeval_x r
    have hu : IsUnit (aeval (ρ P0.x) P0.g) := by
      rw [aeval_algHom_apply]
      exact P0.hasMap.2.map ρ
    have e' : ρ r * aeval (ρ P0.x) P0.g ^ n = aeval (ρ P0.x) p := by
      rw [aeval_algHom_apply, aeval_algHom_apply, ← map_pow, ← map_mul, e]
    have hr : ρ r = aeval (ρ P0.x) p / aeval (ρ P0.x) P0.g ^ n := by
      rw [← e', mul_div_cancel_right₀ _ (pow_ne_zero n hu.ne_zero)]
    rw [hr]
    exact div_mem (hpoly p) (pow_mem (hpoly _) n)
  have hS : ∀ s : B ⊗[A] R',
      algebraMap (B ⊗[A] R' ⧸ 𝔭) E (Ideal.Quotient.mk 𝔭 s) ∈ separableClosure L E := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul b r =>
      have hbr : (b ⊗ₜ[A] r : B ⊗[A] R') = algebraMap B (B ⊗[A] R') b * ((1 : B) ⊗ₜ r) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hbr, map_mul, map_mul]
      refine mul_mem ?_ (hρ r)
      have hb : algebraMap (B ⊗[A] R' ⧸ 𝔭) E (Ideal.Quotient.mk 𝔭 (algebraMap B (B ⊗[A] R') b)) =
          algebraMap L E (algebraMap B L b) := by
        rw [← IsScalarTower.algebraMap_apply B L E, IsScalarTower.algebraMap_apply B (B ⊗[A] R' ⧸ 𝔭) E,
          Ideal.Quotient.mk_algebraMap]
      rw [hb]
      exact IntermediateField.algebraMap_mem _ _
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
  apply (separableClosure.eq_top_iff L E).mp
  rw [eq_top_iff]
  intro e _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (B ⊗[A] R' ⧸ 𝔭) e
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact div_mem (hS a) (hS b)

end RamanujanPetersson.EtSheaves.InertiaLift

end

end

-- ===== S4.Def_RP_EtSheaves_LocalEx =====
section

/-!
# S4-EtSheaves, O10f part c1: local existence of sections with prescribed generic germs

Let `f : F_x̄₀ → G_x̄₀` be a `Gal(κ(x0)^sep/κ(x0))`-equivariant linear map between the stalks of two etale sheaves at
the geometric point `x̄₀ = geomPtAt x0`. Let `h : T → X` be etale with `h^* G ≅ M_T` constant and with at most one point
of `T` over `x0`. Then for every section `z ∈ F(T)` there is `y ∈ G(T)` whose germ at every lift `b` of `x̄₀` to `T` is
`f` of the germ of `z` at `b` (`exists_good`).

Proof: fix one lift `b'`; every element of `G_x̄₀` is the germ at `b'` of a section over `T` (`G` is constant there), so
choose `y` with germ `f(z_{b'})`. Any other lift `b` has the same centre (the unique point over `x0`), hence differs
from `b'` by a Galois element `σ`, which moves germs of `F` and `G` alike; equivariance of `f` finishes.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace LocalEx

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X)

/-- Every lift of `geomPtAt x0` to an etale `W` has its centre over `x0`. -/
theorem centre_over (W : X.Etale) (b : (geomPtAt x0).point.fiber.obj W) :
    W.hom (((geomPtAt x0).liftOf b).left (IsLocalRing.closedPoint (SeparableClosure (X.residueField x0)))) =
      x0 := by
  have hw : ((geomPtAt x0).liftOf b).left ≫ W.hom = (geomPtAt x0).pt := Over.w ((geomPtAt x0).liftOf b)
  have h1 : (((geomPtAt x0).liftOf b).left ≫ W.hom)
      (IsLocalRing.closedPoint (SeparableClosure (X.residueField x0))) =
      (geomPtAt x0).pt (IsLocalRing.closedPoint (SeparableClosure (X.residueField x0))) :=
    congrArg (fun φ => φ (IsLocalRing.closedPoint (SeparableClosure (X.residueField x0)))) hw
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans
    (h1.trans ((congrArg (geomPtAt x0).pt (Subsingleton.elim _ _)).trans (center_geomPtAt x0)))

end LocalEx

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

/-- `y ∈ G(U)` is good for `z ∈ F(U)`: its generic germs are the images under `f` of those of `z`. -/
def Good (U : X.Etale) (z : F.obj.obj (op U)) (y : G.obj.obj (op U)) : Prop :=
  ∀ a : (geomPtAt x0).point.fiber.obj U,
    ((geomPtAt x0).point.toPresheafFiber U a G.obj).hom y = f (((geomPtAt x0).point.toPresheafFiber U a F.obj).hom z)

end FullAbs

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_SgUnit =====
section

/-!
# S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)

For `g : Y ⟶ X` and a `Λ`-module `M`, `uC g M : M_X ⟶ g_* M_Y` is the sheafified map sending a constant section `m`
over `V` to the constant section `m` over `V ×_X Y` (`uC_constUnit`).
* `mono_uC`: it is a monomorphism when every nonempty etale `V` has nonempty `V ×_X Y` (constant sections over a
  nonempty object are injective, `constUnit_injective`, and every section is locally constant);
* `epi_uC`: it is an epimorphism when every point of every etale `V` has an etale neighbourhood `V'` with
  `V' ×_X Y` having at most one point (every section of `M_Y` over such an object is constant, `eq_constUnit`);
* **`isIso_uC_genPt`**, **`unitIsoPush`**: for `A` a noetherian integrally closed domain, `U = Spec A`, `η` its
  generic point and `g = Spec κ(η) ⟶ U`: `Λ_U ≅ g_* Λ_η` (charts with one generic point, `ChartSch.hChart`, and
  `g` a preimmersion, so `V ×_U Spec κ(η) ↪ V`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

namespace SgUnit

universe u

section General

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}} (g : Y ⟶ X) (M : ModuleCat.{u} Λ)

/-- Constant sections are stable under restriction. -/
theorem cU_map {V W : Y.Etale} (f : V ⟶ W) (n : M) :
    ((constSh Λ Y M).obj.map f.op).hom ((constUnit M W).hom n) = (constUnit M V).hom n :=
  (congrArg (fun φ => φ.hom n)
    ((toSheafify Y.smallEtaleTopology (constPre M)).naturality f.op)).symm

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

theorem genPt_mem' (O : Set (Spec (CommRingCat.of A))) (hO : IsOpen O) (hne : O.Nonempty) :
    GenBr.genPt A ∈ O := by
  rw [GenBr.genPt_eq]
  exact ((genericPoint_spec (Spec (CommRingCat.of A))).mem_open_set_iff hO).2 (by simpa using hne)

end Spec

end SgUnit

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_Plumb =====
section

/-!
# S4-EtSheaves, O10c part 4: from `IsLisse` to a standard etale chart

`κ(η)^sep` is an `A`-algebra through `A → κ(η)` (`genAlgA`), and `Spec` of this map is the generic geometric point
`η̄` (`spec_algebraMap`). For a lisse `F` on `Spec A` and a prime `P` of `A` there are a standard etale `A`-algebra
`R'` and a prime `u` of `R'` over `P` such that every `σ ∈ Gal(κ(η)^sep/κ(η))` fixing the image of an `A`-algebra
map `ψ : R' → κ(η)^sep` acts trivially on the generic stalk `F_η̄` (`exists_chart`).
-/

set_option autoImplicit false
set_option warn.classDefReducibility false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.Plumb

open GenBr

variable (A : Type) [CommRing A] [IsDomain A]

/-- The map `A → κ(η)` to the residue field at the generic point. -/
def toGen : A →+* genField A :=
  (Scheme.Spec.residueFieldIso (CommRingCat.of A) (genPt A)).inv.hom.comp
    (algebraMap A (genPt A).asIdeal.ResidueField)

end RamanujanPetersson.EtSheaves.Plumb

end

end

-- ===== S4.Def_RP_EtSheaves_EssSurj =====
section

/-!
# S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations

`A` is a noetherian integrally closed domain with fraction field `K`, `η` the generic point of `Spec A`.
* `full`: every Galois-equivariant map of generic stalks `F_η̄ → G_η̄` (`G` lisse) is the stalk of a sheaf map;
* `fibRep`: the Galois action on the generic stalk of a lisse `F` factors through `π₁ = Pi1 A K`, with open kernel
  (`isOpen_ker_fibRep`);
* `nonempty_iso_of_stalk`: lisse sheaves with equivariantly isomorphic generic stalks are isomorphic;
* **`essSurj`**: every lisse `F` is isomorphic to the sheaf `F_V` of its fibre representation `V = F_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.EssSurj

open GenBr TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Full

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {Λ : Type} [CommRing Λ]

/-- The generic point lies in every nonempty open subset of `Spec A`. -/
theorem genPt_mem (O : Set (Spec (CommRingCat.of A))) (hO : IsOpen O) (hne : O.Nonempty) : genPt A ∈ O := by
  rw [genPt_eq]
  exact ((genericPoint_spec (Spec (CommRingCat.of A))).mem_open_set_iff hO).2 (by simpa using hne)

end Full

section Rep

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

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

/-- The element `1` of the stalk `(Λ_X)_x̄ ≅ Λ`. -/
def oneStalk (x : X) : stalk Λ (unitSh Λ X) x :=
  (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).inv.hom (1 : Λ)

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Supp =====
section

/-!
# S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)

For `c : Λ_X ⟶ F`:

* `sc c V := c(1) ∈ F(V)`; `sc_map` (restriction), `sc_comp`, `stalk_sc` (the stalk value at `1` is the germ of
  `sc c V`), **`stalk_eq_zero_of`** (`sc c V = 0` kills the stalk at every point of the image of `V`),
  **`eq_zero_of`** (`c = 0` when every point has such a `V`), **`exists_local_sc`** (local lifts of `sc c` along an
  epimorphism);
* on `X = Spec A`: **`exists_affine`** (every étale `V` is covered by `specEt A R` with `R` étale over `A`),
  `Good c` (points with a vanishing neighbourhood) and **`isOpen_good`** (Chevalley: `Spec R → Spec A` is open).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Supp

open RamanujanPetersson.EtSheaves

section General

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- The section `c(1)` over `V`. -/
def sc {F : EtSh Λ X} (c : unitSh Λ X ⟶ F) (V : X.Etale) : F.obj.obj (op V) :=
  (c.hom.app (op V)).hom ((constUnit (ModuleCat.of Λ Λ) V).hom 1)

theorem sc_map {F : EtSh Λ X} (c : unitSh Λ X ⟶ F) {V W : X.Etale} (f : V ⟶ W) :
    (F.obj.map f.op).hom (sc c W) = sc c V := by
  have h1 := congrArg (fun φ => φ.hom ((constUnit (ModuleCat.of Λ Λ) W).hom 1)) (c.hom.naturality f.op)
  have h2 := (toSheafify X.smallEtaleTopology (constPre (X := X) (ModuleCat.of Λ Λ))).naturality f.op
  change 𝟙 _ ≫ constUnit (ModuleCat.of Λ Λ) V = constUnit (ModuleCat.of Λ Λ) W ≫ (unitSh Λ X).obj.map f.op at h2
  rw [Category.id_comp] at h2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [sc, sc, ← h1, h2, ModuleCat.hom_comp, LinearMap.comp_apply]

theorem sc_comp {F G : EtSh Λ X} (c : unitSh Λ X ⟶ F) (φ : F ⟶ G) (V : X.Etale) :
    sc (c ≫ φ) V = (φ.hom.app (op V)).hom (sc c V) := rfl

theorem sc_add {F : EtSh Λ X} (c c' : unitSh Λ X ⟶ F) (V : X.Etale) : sc (c + c') V = sc c V + sc c' V := by
  simp [sc]

theorem sc_sub {F : EtSh Λ X} (c c' : unitSh Λ X ⟶ F) (V : X.Etale) : sc (c - c') V = sc c V - sc c' V := by
  have h := sc_add (c - c') c' V
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]

/-- Points of `Spec A` with an étale neighbourhood on which `c(1)` vanishes. -/
def Good {F : EtSh Λ (Spec (CommRingCat.of A))} (c : unitSh Λ (Spec (CommRingCat.of A)) ⟶ F) :
    Set (Spec (CommRingCat.of A)) :=
  {y | ∃ (V : (Spec (CommRingCat.of A)).Etale) (w : V.left), V.hom w = y ∧ sc c V = 0}

theorem isOpen_good {F : EtSh Λ (Spec (CommRingCat.of A))} (c : unitSh Λ (Spec (CommRingCat.of A)) ⟶ F) :
    IsOpen (Good A c) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨V, w, hw, h0⟩
  obtain ⟨R, _, _, _, F, r, hr⟩ := exists_affine A V w
  have h0' : sc c (LT.specEt A R) = 0 := by rw [← sc_map c F, h0, map_zero]
  refine ⟨Set.range (PrimeSpectrum.comap (algebraMap A R)), ?_, ?_, ?_⟩
  · rintro _ ⟨r', rfl⟩
    exact ⟨LT.specEt A R, r', rfl, h0'⟩
  · exact (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := A) (S := R)).isOpen_range
  · refine ⟨r, ?_⟩
    rw [← hw, ← hr]
    exact congrArg (fun f => f r) (MorphismProperty.Over.w F).symm

end Spec

end RamanujanPetersson.EtCompact.Supp

end

end

-- ===== S4.Def_RP_EtCompact_KCe =====
section

/-!
# S4-EtCompact, part 53: the Kummer condition for elements (F7b of plan v5)

* `KCAt hζ q u e a` (one fibre point `a`, elements `u i ∈ B`), `KCe` (every fibre point); `kc_iff`: the condition
  `LT.KC` for units is `KCe` for their values;
* **`kc_of_one`**: over `g^* Spec B` with a single point, the condition at one fibre point gives it everywhere
  (Galois transitivity, conjugation of obstructions, `τ ζ = ζ`);
* `kcat_map`, `kce_map` (restriction along `B →ₐ[A] B'`), `obs_sub`;
* `good_iff` (`y ∈ Good c` iff the stalk of `c` at `1` vanishes), `good_sub`, `good_comp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.KCe

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer
  RamanujanPetersson.EtCompact.LT

section ObsSub

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {MN MI : Type*} [AddCommGroup MN] [Module Λ MN]
  [AddCommGroup MI] [Module Λ MI] {ρ : Representation Λ G MI} {ι : MN →ₗ[Λ] MI}

theorem obs_sub (hι : Function.Injective ι) {m m' : MI} {σ : G} (h : ∃ n, ι n = ρ σ m - m)
    (h' : ∃ n, ι n = ρ σ m' - m') : Obs.obs ρ ι (m - m') σ = Obs.obs ρ ι m σ - Obs.obs ρ ι m' σ :=
  Obs.obs_eq_of hι (by rw [map_sub, Obs.obs_spec h, Obs.obs_spec h', map_sub]; abel)

end ObsSub

section Sheaves

end Sheaves

section Good

end Good

end RamanujanPetersson.EtCompact.KCe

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

theorem twAct_apply (χ : Gal x0 → M) (σ : Gal x0) (v : M × Λ) :
    twAct x0 χ σ v = (v.1 + v.2 • χ σ, v.2) := rfl

/-- The twisted representation (for additive `χ`). -/
def twRep (χ : Gal x0 → M) (hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ) : Representation Λ (Gal x0) (M × Λ) where
  toFun := twAct x0 χ
  map_one' := LinearMap.ext fun v => by
    have h1 : χ 1 = 0 := by
      have h := hχ 1 1
      rw [mul_one] at h
      exact left_eq_add.mp h
    rw [Module.End.one_apply, twAct_apply, h1, smul_zero, add_zero]
  map_mul' σ τ := LinearMap.ext fun v => by
    rw [Module.End.mul_apply, twAct_apply, twAct_apply, twAct_apply, hχ, smul_add]
    ext
    · show v.1 + (v.2 • χ σ + v.2 • χ τ) = v.1 + v.2 • χ τ + v.2 • χ σ
      abel
    · rfl

end Mod

end RamanujanPetersson.EtCompact.Twist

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

section Cop

variable {ι : Type u} (S : ι → Y.Etale)

variable {S} {T : Y.Etale} (g : ∀ k, S k ⟶ T)

theorem copι_desc (k : ι) : copι S k ≫ copDesc g = g k :=
  MorphismProperty.Over.Hom.ext (Sigma.ι_desc _ _)

theorem copι_left (k : ι) : (copι S k).left = Sigma.ι (fun k => (S k).left) k := rfl

variable (S) in
theorem cop_jointly (z : (cop S).left) : ∃ k s, (copι S k).left s = z := by
  obtain ⟨⟨k, s⟩, rfl⟩ := (sigmaMk fun k => (S k).left).surjective z
  refine ⟨k, s, ?_⟩
  show Sigma.ι (fun k => (S k).left) k s = _
  exact (sigmaMk_mk (fun k => (S k).left) k s).symm

theorem copDesc_surjective (hg : ∀ x : T.left, ∃ k s, (g k).left s = x) :
    Function.Surjective (copDesc g).left := by
  intro x
  obtain ⟨k, s, rfl⟩ := hg x
  refine ⟨(copι S k).left s, ?_⟩
  rw [← Scheme.Hom.comp_apply]
  exact congrArg (fun φ : S k ⟶ T => φ.left s) (copι_desc g k)

variable (S) in
theorem cop_cover : Sieve.ofArrows S (copι S) ∈ Y.smallEtaleTopology (cop S) := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 (by
    obtain ⟨k, s, hs⟩ := cop_jointly S z
    exact ⟨k, s, hs⟩)

end Cop

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_CartanA =====
section

/-!
# S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)

`cechC Λ F f` is the Cech complex of the etale sheaf `F` along `f : V ⟶ W`; `CechExact Λ F` says it is exact in
degrees `≥ 1` for every surjective `f` between affine etale objects. For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of etale sheaves:
* **`sections_surj`**: if `X₁` is Cech-exact, `X₂(T) → X₃(T)` is surjective for every affine `T`;
* **`cechExact_X₃`**: if `X₁` and `X₂` are Cech-exact, so is `X₃`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology Opposite Simplicial
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable (Λ : Type u) [CommRing Λ] {Y : Scheme.{u}}

variable {Λ}

/-- The Cech differential, typed on sections over the nerve. -/
abbrev cd (F : EtSh Λ Y) {V W : Y.Etale} (f : V ⟶ W) (i j : ℕ) :
    F.obj.obj (op (nv f i)) ⟶ F.obj.obj (op (nv f j)) :=
  (cechC Λ F f).d i j

/-- The face maps `N₁ ⟶ N₀`. -/
abbrev dl {V W : Y.Etale} (f : V ⟶ W) (i : Fin 2) : nv f 1 ⟶ nv f 0 := (Arrow.mk f).cechNerve.δ i

theorem cech_d_nat {F G : EtSh Λ Y} (φ : F ⟶ G) {V W : Y.Etale} (f : V ⟶ W) (i j : ℕ)
    (x : F.obj.obj (op (nv f i))) :
    (cd G f i j).hom ((φ.hom.app (op (nv f i))).hom x) = (φ.hom.app (op (nv f j))).hom ((cd F f i j).hom x) := by
  have h := congrArg (fun h => h.hom x) ((cechMap φ f).comm i j)
  exact h

theorem cd_cd (F : EtSh Λ Y) {V W : Y.Etale} (f : V ⟶ W) (i j k : ℕ) (x : F.obj.obj (op (nv f i))) :
    (cd F f j k).hom ((cd F f i j).hom x) = 0 := by
  have h := congrArg (fun h => h.hom x) ((cechC Λ F f).d_comp_d i j k)
  exact h

theorem cech_d0 (F : EtSh Λ Y) {V W : Y.Etale} (f : V ⟶ W) :
    cd F f 0 1 = F.obj.map (dl f 0).op - F.obj.map (dl f 1).op :=
  (d_eq (X := (Arrow.mk f).cechNerve.rightOp ⋙ F.obj) 0).trans
    (objD_zero ((Arrow.mk f).cechNerve.rightOp ⋙ F.obj))

theorem cech_d0_apply (F : EtSh Λ Y) {V W : Y.Etale} (f : V ⟶ W) (x : F.obj.obj (op (nv f 0))) :
    (cd F f 0 1).hom x = (F.obj.map (dl f 0).op).hom x - (F.obj.map (dl f 1).op).hom x := by
  rw [cech_d0]
  rfl

theorem cech_exact_elt (F : EtSh Λ Y) {V W : Y.Etale} (f : V ⟶ W) (i j k : ℕ) (hj : j = i + 1) (hk : k = i + 2)
    (h : (cechC Λ F f).ExactAt j) (x : F.obj.obj (op (nv f j))) (hx : (cd F f j k).hom x = 0) :
    ∃ y : F.obj.obj (op (nv f i)), (cd F f i j).hom y = x := by
  subst hj hk
  exact (exactAt_iff_elt _ i).1 h x hx

theorem cech_exactAt_of_elt (F : EtSh Λ Y) {V W : Y.Etale} (f : V ⟶ W) (n : ℕ)
    (h : ∀ x : F.obj.obj (op (nv f (n + 1))), (cd F f (n + 1) (n + 2)).hom x = 0 →
      ∃ y : F.obj.obj (op (nv f n)), (cd F f n (n + 1)).hom y = x) :
    (cechC Λ F f).ExactAt (n + 1) :=
  (exactAt_iff_elt _ n).2 h

section Nerve0

variable {V T : Y.Etale} (f : V ⟶ T)

/-- The structure map `N₀ ⟶ T`. -/
abbrev base0 : nv f 0 ⟶ T := WidePullback.base (fun _ : Fin 1 => f)

/-- The projection `N₀ ⟶ V` (an isomorphism). -/
abbrev pi0 : nv f 0 ⟶ V := WidePullback.π (fun _ : Fin 1 => f) 0

theorem pi0_arrow : pi0 f ≫ f = base0 f := WidePullback.π_arrow _ 0

theorem δ_π0 (i : Fin 2) :
    dl f i ≫ WidePullback.π (fun _ : Fin 1 => f) 0 =
      WidePullback.π (fun _ : Fin 2 => f) (i.succAbove 0) :=
  δ_π f i 0

theorem δ_base0 (i : Fin 2) :
    dl f i ≫ WidePullback.base (fun _ : Fin 1 => f) =
      WidePullback.base (fun _ : Fin 2 => f) :=
  δ_base f i

theorem base0_surj (hf : Function.Surjective f.left) : Function.Surjective (base0 f).left := by
  have : IsIso (pi0 f).left := Functor.map_isIso (Scheme.Etale.forget Y ⋙ CategoryTheory.Over.forget Y) (pi0 f)
  have e : (base0 f).left = (pi0 f).left ≫ f.left :=
    congrArg (fun φ : nv f 0 ⟶ T => φ.left) (pi0_arrow f).symm
  intro t
  obtain ⟨v, rfl⟩ := hf t
  refine ⟨(inv (pi0 f).left) v, ?_⟩
  rw [e, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (inv (pi0 f).left), IsIso.inv_hom_id]
  rfl

end Nerve0

section Sec

end Sec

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

theorem orbVals_finite [CompactSpace G] (hρ : IsDiscreteRep ρ) {f : G × G → M} (hf : IsLocallyConstant f) :
    (orbVals ρ f).Finite :=
  hf.range_finite.biUnion fun v _ => (hρ.lc_orbit v).range_finite

theorem self_mem_orbVals (f : G × G → M) (p : G × G) : f p ∈ orbVals ρ f := by
  have h := mem_orbVals (ρ := ρ) f 1 p
  rwa [map_one, Module.End.one_apply] at h

theorem orbSub_stable (f : G × G → M) (σ : G) {m : M} (hm : m ∈ orbSub ρ f) : ρ σ m ∈ orbSub ρ f := by
  have h : orbSub ρ f ≤ (orbSub ρ f).comap (ρ σ).toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    intro t ht
    obtain ⟨v, ⟨p, rfl⟩, ht⟩ := Set.mem_iUnion₂.1 ht
    obtain ⟨τ, rfl⟩ := ht
    have h' := mem_orbVals (ρ := ρ) f (σ * τ) p
    rw [map_mul, Module.End.mul_apply] at h'
    rw [SetLike.mem_coe, AddSubgroup.mem_comap]
    exact AddSubgroup.subset_closure h'
  exact AddSubgroup.mem_comap.1 (h hm)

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

variable {X : Type*} [AddCommGroup X] [Module Λ X] (σ : Representation Λ H X)

theorem mem_sub {f : G → X} : f ∈ sub H σ ↔ ∀ (h : H) (g : G), f (h * g) = σ h (f g) := Iff.rfl

end Def

section Counit

end Counit

section Disc

end Disc

end RamanujanPetersson.EtCompact.CoInd

end

end

-- ===== S4.Def_RP_EtCompact_Ext1 =====
section

/-!
# S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)

* `mk₀_injective`;
* **`extClass_eq_zero_iff`**: the class of a short exact `0 → X₁ → X₂ → X₃ → 0` vanishes iff `X₁ → X₂` has a
  retraction;
* **`exists_extClass_eq`** (enough injectives): every `e ∈ Ext¹(X₃, X₁)` is the class of a short exact sequence
  `0 → X₁ → P → X₃ → 0` (pull back an injective presentation of `X₁`).
-/

set_option autoImplicit false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

open Abelian

section Pullback

variable [EnoughInjectives C] {X₁ X₃ : C}

variable (s : X₃ ⟶ cokernel (Injective.ι X₁))

/-- The comparison map from the pull-back sequence to the injective presentation. -/
def pbHom : pbSES s ⟶ injPres X₁ where
  τ₁ := 𝟙 X₁
  τ₂ := pullback.fst _ _
  τ₃ := s
  comm₁₂ := (Category.id_comp _).trans (pullback.lift_fst _ _ _).symm
  comm₂₃ := pullback.condition

omit [HasExt C] in
theorem pbSES_shortExact : (pbSES s).ShortExact := by
  have hP := injPres_shortExact X₁
  have hm : Mono (pbSES s).f := by
    have : (pbSES s).f ≫ pullback.fst _ _ = Injective.ι X₁ := pullback.lift_fst _ _ _
    exact mono_of_mono_fac this
  have he : Epi (pbSES s).g := by
    show Epi (pullback.snd _ _)
    infer_instance
  refine ShortComplex.ShortExact.mk' ?_ hm he
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun {W} k hk => hP.exact.lift (k ≫ pullback.fst _ _) ?_) (fun {W} k hk => ?_) (fun {W} k hk m hm' => ?_))
  · show (k ≫ pullback.fst _ _) ≫ cokernel.π (Injective.ι X₁) = 0
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have : k ≫ pullback.snd _ _ = 0 := hk
    rw [this, zero_comp]
  · apply pullback.hom_ext
    · simp only [pbSES, Category.assoc, pullback.lift_fst]
      exact hP.exact.lift_f _ _
    · simp only [pbSES, Category.assoc, pullback.lift_snd, comp_zero]
      exact hk.symm
  · rw [← cancel_mono (injPres X₁).f, hP.exact.lift_f, ← hm']
    simp only [pbSES, injPres, Category.assoc, pullback.lift_fst]

end Pullback

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_FVMap =====
section

/-!
# S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms

* `eqShMap`: a map `φ : S ⟶ S'` intertwining `a, b` with `a', b'` restricts to the equaliser subsheaves.
* `cMap f : V_X ⟶ W_X` (constant sheaf map), `cMap_constUnit`; `sMap f : SV V ⟶ SV W`.
* `FVMap f hf : F_V ⟶ F_W` for a `G`-equivariant `f : V →ₗ W`; `eT_FVMap`, `FVMap_unitFV`.
* `stalkFV_FVMap`, `stalkFVAt_FVMap`, `stalkFVAt_FVMap_hom`: under `stalkFVAt`, the stalk map of `FVMap f` is `f`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section EqMap

universe u

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}}

variable {S S' : EtSh Λ Z} {ι : Type*} (a b : ι → (S ⟶ S)) (a' b' : ι → (S' ⟶ S')) (φ : S ⟶ S')
  (ha : ∀ i, a i ≫ φ = φ ≫ a' i) (hb : ∀ i, b i ≫ φ = φ ≫ b' i)

/-- `φ` on sections of the equaliser. -/
def eqShMapLin (U : Z.Etale) : eqSecSub S a b U →ₗ[Λ] eqSecSub S' a' b' U where
  toFun s := ⟨(φ.hom.app (op U)).hom s.1, (mem_eqSecSub S' a' b' _).2 fun i =>
    (app_comm (ha i) U s.1).symm.trans ((congrArg (fun t => (φ.hom.app (op U)).hom t)
      ((mem_eqSecSub S a b _).1 s.2 i)).trans (app_comm (hb i) U s.1))⟩
  map_add' s t := Subtype.ext (map_add _ s.1 t.1)
  map_smul' c s := Subtype.ext (map_smul _ c s.1)

end EqMap

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]

/-- The map of constant sheaves `V_X ⟶ W_X` induced by `f`. -/
def cMap (f : V →ₗ[Λ] W) : VX A Λ V ⟶ VX A Λ W :=
  (constantSheaf (SX A).smallEtaleTopology (ModuleCat.{0} Λ)).map (ModuleCat.ofHom f)

theorem cMap_constUnit (f : V →ₗ[Λ] W) (U : (SX A).Etale) (v : V) :
    ((cMap Λ f).hom.app (op U)).hom ((constUnit (ModuleCat.of Λ V) U).hom v) =
      (constUnit (ModuleCat.of Λ W) U).hom (f v) :=
  (congrArg (fun η => (η.app (op U)).hom v) (toSheafify_naturality (SX A).smallEtaleTopology
    ((Functor.const ((SX A).Etale)ᵒᵖ).map (ModuleCat.ofHom f)))).symm

theorem th_cMap (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W) (f : V →ₗ[Λ] W)
    (hf : ∀ g : C.G, f ∘ₗ ρV g = ρW g ∘ₗ f) (σ : C.G) :
    th C Λ ρV σ ≫ cMap Λ f = cMap Λ f ≫ th C Λ ρW σ := by
  have h : ModuleCat.ofHom (ρV σ⁻¹) ≫ ModuleCat.ofHom f = ModuleCat.ofHom f ≫ ModuleCat.ofHom (ρW σ⁻¹) := by
    ext v
    exact LinearMap.congr_fun (hf σ⁻¹) v
  unfold th cMap
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_SheafExt =====
section

/-!
# S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`

* `isRepExt_stalk`: the stalk at `x̄` of a short exact `0 → G → P → Λ_X → 0` is an extension of Galois
  representations (`unitCoord : (Λ_X)_x̄ ≅ Λ`);
* `extMap` (algebra): the map of extensions over `u : M₁ → M₂` in the coordinates `extIso`, with
  `extMap_equivariant`, `extMap_i`, `extMap_w`;
* `Realizes c f g w`: `w` lifts `1` and `σ w - w = f (c σ)` at the generic stalk;
* **`extClass_comp_eq`**: if `S₁` realizes `c₁`, `S₂` realizes `c₂` (`S₂` lisse in the middle) and `u_η̄ ∘ c₁ = c₂`,
  then `[S₁] ∘ u = [S₂]` in `Ext¹(Λ_X, G₂)`;
* `exists_iso_of_stalk`: lisse sheaves with equivariantly isomorphic generic stalks are isomorphic, with the given
  stalk map.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

universe u

section Alg

end Alg

section General

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ] (x : X)

/-- The coordinate `(Λ_X)_x̄ ≅ Λ`. -/
abbrev unitCoord : stalk Λ (unitSh Λ X) x →ₗ[Λ] Λ :=
  (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).hom.hom

end General

section Spec

end Spec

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

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]

open Abelian

/-- **Dimension shifting**: if `Ext¹(A, I/F) = 0` for every injective presentation `F ↪ I`, then
`Ext^(n+2)(A, -) = 0`. -/
theorem ext_eq_zero_of_coker (A : C) (h : ∀ (F : C) (e : Ext.{w} A (cokernel (Injective.ι F)) 1), e = 0) :
    ∀ (n : ℕ) (F : C) (e : Ext.{w} A F (n + 2)), e = 0 := by
  intro n
  induction n with
  | zero =>
    intro F e
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ A (injPres_shortExact F) e
      (Ext.eq_zero_of_injective _) (show 1 + 1 = 0 + 2 from rfl)
    rw [h F x₃, Ext.zero_comp]
  | succ n ih =>
    intro F e
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ A (injPres_shortExact F) e
      (Ext.eq_zero_of_injective _) (show n + 2 + 1 = n + 1 + 2 by omega)
    rw [ih _ x₃, Ext.zero_comp]

end Gen

section Rep

end Rep

section Point

universe u

end Point

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_KumDec =====
section

/-!
# S4-EtCompact, part 46: every finite-image Galois character is a sum of Kummer characters (F3 of plan v5)

Setting of `Def_RP_Kummer_Gal`: fields `K ⊆ E`, a subgroup `Γ ≤ Aut_K(E)`, a primitive `N`-th root of unity `ζ` fixed
by `Γ`, and `E` containing all `N`-th roots of its nonzero elements.

* `kchar_level`: level change, `kchar_d(α) σ = kchar_N(β) σ mod d` when `β ^ (N / d) = α`;
* `exists_kchar_lift`: every locally constant additive `c : Γ → ZMod d` (`d ∣ N`) is `kchar_N(β) mod d`;
* **`exists_kdec`**: every locally constant additive `χ : Γ → Λ` with finite image (`N • Λ = 0`) is
  `σ ↦ ∑ i, (kchar_N (β i) σ).val • e i` for finitely many radicals `β i` (structure theorem for the finite group
  `χ(Γ)`, then `exists_kchar_lift` on each cyclic factor).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtCompact.KumDec

open RamanujanPetersson.Kummer

noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E] {Γ : Subgroup (E ≃ₐ[K] E)}

/-- Every locally constant additive character `Γ → ZMod d` (`d ∣ N`) is a Kummer character of level `N`, mod `d`. -/
theorem exists_kchar_lift {N d : ℕ} [NeZero N] [NeZero d] (hdN : d ∣ N) {ζ : E} (hζ : IsPrimitiveRoot ζ N)
    (hζΓ : ∀ σ ∈ Γ, σ ζ = ζ) (hroot : ∀ x : E, x ≠ 0 → ∃ y : E, y ^ N = x) (c : Γ → ZMod d)
    (hc : IsLocallyConstant c) (hhom : ∀ σ τ : Γ, c (σ * τ) = c σ + c τ) :
    ∃ β ∈ rad Γ N, ∀ σ : Γ, c σ = (((kchar hζ β σ).val : ℕ) : ZMod d) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hd0 : d ≠ 0 := NeZero.ne d
  have hq0 : N / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdN)
    (Nat.pos_of_ne_zero hd0)).ne'
  have hζd : IsPrimitiveRoot (ζ ^ (N / d)) d := by
    have h := hζ.pow_of_dvd hq0 (Nat.div_dvd_of_dvd hdN)
    rwa [Nat.div_div_self hdN hN0] at h
  have hζdΓ : ∀ σ ∈ Γ, σ (ζ ^ (N / d)) = ζ ^ (N / d) := fun σ hσ => by rw [map_pow, hζΓ σ hσ]
  obtain ⟨α, hα, hαc⟩ := exists_kchar_eq hζd hζdΓ c hc hhom
  obtain ⟨y, hy⟩ := hroot (α : E) α.ne_zero
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0] at hy
    exact α.ne_zero hy.symm
  obtain ⟨β, hβα⟩ : ∃ β : Eˣ, β ^ (N / d) = α := by
    refine ⟨(Units.mk0 y hy0) ^ d, Units.ext ?_⟩
    rw [← pow_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Nat.mul_div_cancel' hdN, hy]
  have hβ : β ∈ rad Γ N := by
    intro σ hσ
    have e : (β : E) ^ N = (α : E) ^ d := by
      rw [← hβα, Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel hdN]
    rw [e]
    exact hα σ hσ
  refine ⟨β, hβ, fun σ => ?_⟩
  rw [← hαc σ]
  exact kchar_level hζ hζd hα hβ hβα σ

end

end RamanujanPetersson.EtCompact.KumDec


end

-- ===== S4.Def_RP_EtCompact_KumForm =====
section

/-!
# S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)

`ζ` a primitive `d`-th root of unity in a field `Ω`, `σ ∈ Aut_K(Ω)`.

* `dlog_mul_of`, `dlog_pow_of` (on `d`-th roots of unity), `ratio_pow_eq_one`;
* **`root_twist_pow`**: from `t c = v π^n`, `γ^d = c`, `ϖ^d = π`: `(γ t / ϖ^n)^d = v t^(d-1)`;
* **`dlog_twist`**: `dlog(σβ/β) = dlog(σγ/γ) - n dlog(σϖ/ϖ)` for `β = γ t / ϖ^n` with `σ t = t`;
* **`sum_twist`**: on a `d`-torsion group, `∑ (a i - n i b).val • e i = ∑ (a i).val • e i - b.val • ∑ n i • e i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtCompact.KumForm

open RamanujanPetersson.Kummer

section Dlog

end Dlog

section Twist

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {d : ℕ} [NeZero d] {ζ : Ω} (hζ : IsPrimitiveRoot ζ d)

theorem dlog_twist (σ : Ω ≃ₐ[K] Ω) {γ t ϖ : Ω} (n : ℕ) (hγ : γ ≠ 0) (ht : t ≠ 0) (hϖ : ϖ ≠ 0) (hσt : σ t = t)
    (hβd : σ ((γ * t / ϖ ^ n) ^ d) = (γ * t / ϖ ^ n) ^ d)
    (hϖd : σ (ϖ ^ d) = ϖ ^ d) :
    dlog hζ (σ (γ * t / ϖ ^ n) / (γ * t / ϖ ^ n)) = dlog hζ (σ γ / γ) - n * dlog hζ (σ ϖ / ϖ) := by
  have hβ : γ * t / ϖ ^ n ≠ 0 := div_ne_zero (mul_ne_zero hγ ht) (pow_ne_zero _ hϖ)
  have hσϖ : σ ϖ ≠ 0 := (map_ne_zero σ).2 hϖ
  have h1 := ratio_pow_eq_one σ hβ hβd
  have h2 := ratio_pow_eq_one σ hϖ hϖd
  have h2n : ((σ ϖ / ϖ) ^ n) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, h2, one_pow]
  have key : σ γ / γ = (σ (γ * t / ϖ ^ n) / (γ * t / ϖ ^ n)) * (σ ϖ / ϖ) ^ n := by
    rw [map_div₀, map_mul, map_pow, hσt, div_pow]
    field_simp
    try ring
  rw [key, dlog_mul_of hζ h1 h2n, dlog_pow_of hζ h2]
  ring

end Twist

section Sum

end Sum

end RamanujanPetersson.EtCompact.KumForm

end

end

-- ===== S4.Def_RP_EtCompact_Chart =====
section

/-!
# S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)

`A` a noetherian integrally closed domain.

* **`exists_chart`**: every point of an étale `V ⟶ Spec A` is hit by `specEt A B ⟶ V` with at most one prime of `B`
  over `(0)` (`ChartAlg.exists_chartAlg` on an affine refinement);
* `subsingleton_pull` (then `g^* Spec B` has one point), `exists_prime_le` (going-down), `nonempty_fib`, `ker_le`
  (`ker φ_a ⊆ P₀` for every fibre point `a` and every prime `P₀`), `alg_injective`;
* **`exists_chart_sc`**: for `φ : G ⟶ C` epi and `b : Λ ⟶ C`, a chart `B` at `x` with a prime `P₀` over `x` on which
  `b(1)` lifts to `G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Chart

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT

variable {A : Type} [CommRing A] [IsDomain A]

section B

variable {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]

theorem subsingleton_pull
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
      P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂) :
    Subsingleton ((etPull (gen A)).obj (specEt A B)).left := by
  constructor
  intro z₁ z₂
  refine SgUnit.fst_injective (GenBr.genPt A) (specEt A B).hom ?_
  have h1 := SgUnit.fst_over (GenBr.genPt A) (specEt A B).hom z₁
  have h2 := SgUnit.fst_over (GenBr.genPt A) (specEt A B).hom z₂
  exact huniq _ _ (congrArg PrimeSpectrum.asIdeal h1) (congrArg PrimeSpectrum.asIdeal h2)

theorem nonempty_fib (P : PrimeSpectrum B) (hP : P.asIdeal.comap (algebraMap A B) = ⊥) : Nonempty (Fib A B) := by
  have h : (specEt A B).hom P = gen A (x0 A) := by
    refine Eq.trans ?_ (Scheme.fromSpecResidueField_apply _ _).symm
    exact PrimeSpectrum.ext hP
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := (specEt A B).hom) (g := gen A) P (x0 A) h
  exact (geomPtAt (x0 A)).exists_fiber ((etPull (gen A)).obj (specEt A B)) z (hz.trans (center_geomPtAt _).symm)

end B

end RamanujanPetersson.EtCompact.Chart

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

end General

section Gen

variable (A : Type) [CommRing A] [IsDomain A]

theorem pt_map_gen : ((geomPtAt (x0 A)).map (gen A)).pt =
    Spec.map ((ptResidueIso (GenBr.genPt A)).hom ≫ CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))) ≫
      (Spec (CommRingCat.of A)).fromSpecResidueField (GenBr.genPt A) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))) ≫
    (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))).fromSpecResidueField (x0 A)) ≫ gen A = _
  rw [← map_ptResidueIso_hom]
  exact congrArg (· ≫ gen A) (Spec.map_comp _ _).symm

theorem sep_gen : @Algebra.IsSeparable ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
    (SeparableClosure (κ0 A)) _ _ ((ptResidueIso (GenBr.genPt A)).hom ≫
      CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))).hom.toAlgebra := by
  let _ : Algebra ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ((ptResidueIso (GenBr.genPt A)).hom ≫
      CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))).hom.toAlgebra
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := κ0 A) (B₁ := SeparableClosure (κ0 A))
    (ptResidueIso (GenBr.genPt A)).symm.commRingCatIsoToRingEquiv (RingEquiv.refl _) ?_
  refine RingHom.ext fun r => ?_
  have e : (ptResidueIso (GenBr.genPt A)).hom.hom ((ptResidueIso (GenBr.genPt A)).inv.hom r) = r :=
    congrArg (fun f => f.hom r) (ptResidueIso (GenBr.genPt A)).inv_hom_id
  exact congrArg (algebraMap (κ0 A) (SeparableClosure (κ0 A))) e

end Gen

end RamanujanPetersson.EtCompact.GPtIso

end

end

-- ===== S4.Def_RP_EtCompact_Shrink =====
section

/-!
# S4-EtCompact: shrinking a neighbourhood of a germ (O8c (B), file C6c1)

* `opn W U`, `opnι W U`: the open etale sub-object of `W` on an open `U ⊆ W`.
* **`exists_shrink`**: for `F` with stalks vanishing at non-closed points (`Y` locally noetherian), a closed point
  `x`, a fibre point `a` of `x̄` over `T` and a germ `m ∈ F_x̄`, there is an etale neighbourhood `g : W ⟶ T` of `a`
  (fibre point `b`) and `z ∈ F(W)` with germ `m` at `b`, all other germs of `z` zero, and `fpt b` the only point
  of `W` over `fpt a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

section Opn

variable {X : Scheme.{u}}

theorem opnι_mem (W : X.Etale) (U : W.left.Opens) (v : (opn W U).left) : (opnι W U).left v ∈ U :=
  (Scheme.Opens.range_ι U).subset ⟨v, rfl⟩

theorem opnι_injective (W : X.Etale) (U : W.left.Opens) : Function.Injective (opnι W U).left :=
  U.ι.isOpenEmbedding.injective

end Opn

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_Step =====
section

/-!
# S4-EtCompact, part 59: the local step at a point (F7e4 of plan v5)

`A` a noetherian integrally closed domain, `g = gen A`, `ι : Ns ⟶ I`, `p : I ⟶ Q` on `Spec κ(η)` exact on stalks,
`c : g_* Q ⟶ C` epi killing `g_* p`, `b : Λ ⟶ C`.

* `eq_of_bot`: over a one-point `g^* Spec B`, two primes of `B` over `(0)` agree;
* **`exists_kill`**: the Kummer condition at one fibre point for elements `u i ∉ P₀` lifts `q` to `I` on an étale
  neighbourhood of `P₀`;
* **`gen_good`**: the generic point lies in `Good b`;
* **`exists_step`**: at `x = (π)`, a global `a : Λ ⟶ g_* Q` with `x ∈ Good (b - a ≫ c)` and `D(π) ⊆ Good (a ≫ c)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Step

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer
  RamanujanPetersson.EtCompact.LT

variable {A : Type} [CommRing A] [IsDomain A]

/-- Over a one-point `g^* Spec B`, two primes of `B` over `(0)` agree. -/
theorem eq_of_bot {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    [Subsingleton ((etPull (gen A)).obj (specEt A B)).left] (P₁ P₂ : PrimeSpectrum B)
    (h₁ : P₁.asIdeal.comap (algebraMap A B) = ⊥) (h₂ : P₂.asIdeal.comap (algebraMap A B) = ⊥) : P₁ = P₂ := by
  have hP : ∀ P : PrimeSpectrum B, P.asIdeal.comap (algebraMap A B) = ⊥ →
      ∃ z : ((etPull (gen A)).obj (specEt A B)).left, pullback.fst (specEt A B).hom (gen A) z = P := by
    intro P hP
    have h : (specEt A B).hom P = gen A (x0 A) := by
      refine Eq.trans ?_ (Scheme.fromSpecResidueField_apply _ _).symm
      exact PrimeSpectrum.ext hP
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (specEt A B).hom) (g := gen A) P (x0 A) h
    exact ⟨z, hz⟩
  obtain ⟨z₁, rfl⟩ := hP P₁ h₁
  obtain ⟨z₂, rfl⟩ := hP P₂ h₂
  rw [Subsingleton.elim (α := ((etPull (gen A)).obj (specEt A B)).left) z₁ z₂]

end RamanujanPetersson.EtCompact.Step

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

theorem opnι_left' {X : Scheme.{u}} (W : X.Etale) (U : W.left.Opens) : (opnι W U).left = U.ι := rfl

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_A_EAlg =====
section

/-!
# S4-EtPBC-A, M4(E), ALG: maps out of a finitely generated sheaf via relations between germs

Fix `e : ∐ Λ[W j] ↠ F` (`J` finite). The generators `gen W e j ∈ F(W j)` are the images of the tautological
sections `taut Λ (W j) ∈ Λ[W j](W j)`. For sections `f j ∈ H(W j)` and `x : P`, `rel W H f x` is the linear map
`(Σ j, fibre of W j at x̄) →₀ Λ → H_x̄`, `l ↦ Σ l(j, a) · germ_a (f j)`.

* `free_stalk_span`, `coprod_span`, **`free_range`**: the stalk of `∐ Λ[W j]` at `x̄` is spanned by the germs of the
  tautological sections (the range of `rel` for `tg W` is everything);
* **`exists_desc`**: if at every `x` the relations of the generators `gen W e` are relations of `f`, there is
  `φ : F ⟶ H` with `φ (gen W e j) = f j`;
* **`mono_stalk`**: if at `x` the relations of `φ (gen W e j)` are relations of `gen W e`, then `φ` is injective on
  the stalk at `x̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC.GenAlg

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ] {P : Scheme.{u}}

/-- The germ of `s ∈ G(T)` at the point `a` of the fibre of `T` over `x̄`. -/
def germ (G : EtSh Λ P) (x : P) {T : P.Etale} (a : (geomPtAt x).point.fiber.obj T) (s : G.obj.obj (op T)) :
    stalk Λ G x :=
  ((geomPtAt x).point.toPresheafFiber T a G.obj).hom s

theorem germ_natural {G H : EtSh Λ P} (φ : G ⟶ H) (x : P) {T : P.Etale} (a : (geomPtAt x).point.fiber.obj T)
    (s : G.obj.obj (op T)) :
    (((geomPtAt x).stalkF Λ).map φ).hom (germ G x a s) = germ H x a ((φ.hom.app (op T)).hom s) :=
  congrArg (fun ψ => ψ.hom s) (GrothendieckTopology.Point.toPresheafFiber_naturality
    (Φ := (geomPtAt x).point) φ.hom T a)

theorem germ_map (G : EtSh Λ P) (x : P) {V T : P.Etale} (g : V ⟶ T) (b : (geomPtAt x).point.fiber.obj V)
    (s : G.obj.obj (op T)) :
    germ G x b ((G.obj.map g.op).hom s) = germ G x ((geomPtAt x).point.fiber.map g b) s :=
  congrArg (fun ψ => ψ.hom s) (GrothendieckTopology.Point.toPresheafFiber_w (Φ := (geomPtAt x).point) g b G.obj)

end RamanujanPetersson.EtPBC.GenAlg

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Fl =====
section

/-!
# S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero

For an etale `e : U ⟶ X` and `V : U.Etale`:
* `res e` is additive and exact (left and right adjoint);
* **`lshFreeIso`**: `Λ[e ∘ V] ≅ e_! Λ[V]`.
For `W : P.Etale`:
* **`freeLshIso`**: `Λ[W] ≅ e_! Λ_W` (`e = W.hom`);
* **`extFree`**: `Ext_P(Λ[W], F) ≃ H(W, F|_W)`, with `extFree_comp_mk₀` (natural in `F`) and `ext_free_eq_zero`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.EtMV

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.GenAlg

universe u

variable {Λ : Type u} [CommRing Λ]

section Free

variable {U X : Scheme.{u}} (e : U ⟶ X) [Etale e]

instance res_additive' : (res e Λ).Additive where
  map_add {_ _ _ _} := Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl))

end Free

section GenFl

universe w₁ v₁ u₁ v₂ u₂

end GenFl

section Obj

end Obj

end RamanujanPetersson.EtPBC.EtMV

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.GenGeo RamanujanPetersson.EtPBC.GenAlg RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.EtTr

universe u

variable {P : Scheme.{u}}

section Sheet

end Sheet

section Lift

variable {W N : P.Etale}

/-- Restriction of a map into a sheet along `c : M ⟶ N`. -/
def dnW {s : N ⟶ W} {V : W.left.Etale} (g : V ⟶ shObj s) {M : P.Etale} (c : M ⟶ N)
    (h : M ⟶ (etComp W.hom).obj V) (hc : h ≫ upP g = c) : shObj (c ≫ s) ⟶ V :=
  MorphismProperty.Over.homMk h.left (by
    have h1 : h.left ≫ g.left = c.left := congrArg (fun φ => φ.left) hc
    show h.left ≫ V.hom = (c ≫ s).left
    exact (congrArg (h.left ≫ ·) (MorphismProperty.Over.w g).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.left) h1)))

theorem dnW_comp {s : N ⟶ W} {V : W.left.Etale} (g : V ⟶ shObj s) {M : P.Etale} (c : M ⟶ N)
    (h : M ⟶ (etComp W.hom).obj V) (hc : h ≫ upP g = c) :
    dnW g c h hc ≫ g ≫ shι s = shι (c ≫ s) ≫ (etPull W.hom).map c := by
  have h1 : h.left ≫ g.left = c.left := congrArg (fun φ => φ.left) hc
  apply MorphismProperty.Over.Hom.ext
  show h.left ≫ g.left ≫ (shι s).left = (shι (c ≫ s)).left ≫ ((etPull W.hom).map c).left
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (shι s).left) h1).trans (lift_comp_core c s))

end Lift

end RamanujanPetersson.EtPBC.EtShap

end

end

-- ===== S4.Def_RP_EtArtinVan_IndIso =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`

`C` a Galois cover with group `G`, `V` a `Λ`-module, `indRep` the action of `G` on `G → V`.

* `bijective_proj`: an additive functor `E` of `Λ`-modules splits `E(ι → V)` as `ι → E V`;
* `cpt T τ`: the `τ`-component on sections of `(G → V)_X` over `T`; `cpt_bijective`, `cpt_map`, `cpt_th`;
* `tL_mul`, `tL_one`, `tE_mul`, `tE_one`: `1 × σ_Y` is an action;
* **`indIso : F_{Ind V} ≅ SV`** (the component at `1`), so `F_{Ind V} ≅ π_* π^* V_X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Split

end Split

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

theorem tL_mul (σ τ : C.G) (U : (SX A).Etale) : tL C σ U ≫ tL C τ U = tL C (σ * τ) U := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, tL_fst]
  · simp only [Category.assoc, tL_snd, tL_snd_assoc, act_mul]

theorem tL_one (U : (SX A).Etale) : tL C 1 U = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · simp only [tL_fst, Category.id_comp]
  · simp only [tL_snd, act_one, Category.comp_id, Category.id_comp]

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

/-- The `τ`-component on sections of `(G → V)_X`. -/
def cpt (T : (SX A).Etale) (τ : C.G) :
    (VX A Λ (C.G → V)).obj.obj (op T) → (VX A Λ V).obj.obj (op T) :=
  fun s => ((cMap Λ (LinearMap.proj (R := Λ) (φ := fun _ : C.G => V) τ)).hom.app (op T)).hom s

end RamanujanPetersson.EtArtinVan.Lisse

end

end


