-- Prove2me | Definitions.hex_4d.hex_be.Def_RPLib_FX_EtArtinVan_001
-- name    : RPLib_FX_EtArtinVan_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:06:19.385697+00:00
-- url     : https://prove2.me/theorems/4dbebfec-1ccf-5f17-ac0d-3c92e0f14d5e
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 001
-- statement:
--   File 001 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
--   * `S4.Def_RP_EtSheaves_Stalk`: S4-EtSheaves, part 1: etale sheaves of `Λ`-modules, geometric points and stalks
--   * `S4.Def_RP_EtSheaves_Pull`: S4-EtSheaves, part 2: base change of the small etale site and pullback of etale sheaves
--   * `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
--   * `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
--   * `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
--   * `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
--   * `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
--   * `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
--   * `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
--   * `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
--   * `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
--   * `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
--   * `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
--   * `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
--   * `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
--   * `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
--   * `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
--   * `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
--   * `S4.Def_RP_EtCompact_Obs`: S4-EtCompact, part 50: the Galois obstruction of a lift (F5 of plan v5)
--   * `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
--   * `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
--   * `S4.Def_RP_EtCompact_StdSub`: S4-EtCompact, B1a: standard étale subalgebras of a separable closure
--   * `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
--   * `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
--   * `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
--   * `S4.Def_RP_EtSheaves_InertiaFix`: S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`
--   * `S4.Def_RP_EtSheaves_FibreNe`: S4-EtSheaves, O10c part 2b: a prime of `B ⊗[A] R'` containing `Q ⊗ 1`
--   * `S4.Def_RP_EtSheaves_InertiaLift`: S4-EtSheaves, O10c part 2c: lifting an inertia element to the separable closure
--   * `S4.Def_RP_EtSheaves_UnramKer`: S4-EtSheaves, O10c part 5a: open kernel of a lisse Galois representation; ranges of normal embeddings
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
--   * `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
--   * `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
--   * `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
--   * `S4.Def_RP_EtCompact_CechAff`: S4-EtCompact: the Cech nerve of an arrow between affine etale objects is affine (O8c (B), file C3)
--   * `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
--   * `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
--   * `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
--   * `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
--   * `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
--   * `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
--   * `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--   * `S4.Def_RP_EtCompact_SuppFin`: S4-EtCompact: supports of sections of sheaves supported on closed points (O8c (B), file C6b)
--   * `S4.Def_RP_EtCompact_KumDec`: S4-EtCompact, part 46: every finite-image Galois character is a sum of Kummer characters (F3 of plan v5)
--   * `S4.Def_RP_EtCompact_KumForm`: S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_1a.hex_ab.Def_RPLib_F2_008
import Definitions.hex_ac.hex_6d.Def_RPLib_F2_066

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 001

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
* `S4.Def_RP_EtSheaves_Stalk`: S4-EtSheaves, part 1: etale sheaves of `Λ`-modules, geometric points and stalks
* `S4.Def_RP_EtSheaves_Pull`: S4-EtSheaves, part 2: base change of the small etale site and pullback of etale sheaves
* `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
* `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
* `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
* `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
* `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
* `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
* `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
* `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
* `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
* `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
* `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
* `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
* `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
* `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
* `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
* `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
* `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
* `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
* `S4.Def_RP_EtCompact_Obs`: S4-EtCompact, part 50: the Galois obstruction of a lift (F5 of plan v5)
* `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
* `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
* `S4.Def_RP_EtCompact_StdSub`: S4-EtCompact, B1a: standard étale subalgebras of a separable closure
* `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
* `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
* `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
* `S4.Def_RP_EtSheaves_InertiaFix`: S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`
* `S4.Def_RP_EtSheaves_FibreNe`: S4-EtSheaves, O10c part 2b: a prime of `B ⊗[A] R'` containing `Q ⊗ 1`
* `S4.Def_RP_EtSheaves_InertiaLift`: S4-EtSheaves, O10c part 2c: lifting an inertia element to the separable closure
* `S4.Def_RP_EtSheaves_UnramKer`: S4-EtSheaves, O10c part 5a: open kernel of a lisse Galois representation; ranges of normal embeddings
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
* `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
* `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
* `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
* `S4.Def_RP_EtCompact_CechAff`: S4-EtCompact: the Cech nerve of an arrow between affine etale objects is affine (O8c (B), file C3)
* `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
* `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
* `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
* `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
* `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
* `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
* `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
* `S4.Def_RP_EtCompact_SuppFin`: S4-EtCompact: supports of sections of sheaves supported on closed points (O8c (B), file C6b)
* `S4.Def_RP_EtCompact_KumDec`: S4-EtCompact, part 46: every finite-image Galois character is a sum of Kummer characters (F3 of plan v5)
* `S4.Def_RP_EtCompact_KumForm`: S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_GalCover =====
section

/-!
# S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

namespace GalCover

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

theorem inertia_eq_bot (Q : Ideal C.B) [hQ : Q.IsPrime] : Q.inertia C.G = ⊥ := C.unramified Q hQ

/-! ## Constants, the geometric subgroup, Frobenius on constants -/

section Constants

end Constants

/-! ## Morphisms of covers -/

/-! ## Etale Galois extensions have trivial inertia (bridge `ofEtale`) -/

section Etale

end Etale

end GalCover

/-! ## The etale fundamental group and the finite-quotient bridge -/

section Pi1

section Bridge

end Bridge

end Pi1

/-! ## Charts over other base rings: the infinity chart and boundary places (review R5) -/

namespace GalCover

section Charts

end Charts

/-! ### The two charts of a base curve inside `𝔸¹`: finite (`Fq[X]`) and infinity (`O_∞`) -/

section CurveCharts

open Polynomial

end CurveCharts

end GalCover

end RamanujanPetersson


end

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

/-- Sheaves of `Λ`-modules on the small etale site of `X`. -/
abbrev EtSh (Λ : Type u) [CommRing Λ] (X : Scheme.{u}) :=
  Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)

/-- A geometric point of `X`: a separably closed field `Ω` and a morphism `Spec Ω ⟶ X`. -/
structure GeomPt (X : Scheme.{u}) where
  Ω : Type u
  [fld : Field Ω]
  [sep : IsSepClosed Ω]
  pt : Spec (CommRingCat.of Ω) ⟶ X

attribute [instance] GeomPt.fld GeomPt.sep

namespace GeomPt

end GeomPt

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

/-- Pointwise description of the covering sieves of the small etale site. -/
theorem mem_smallEtale_iff {Z : Scheme.{u}} (V : Z.Etale) (R : Sieve V) :
    R ∈ Z.smallEtaleTopology V ↔
      ∀ x : V.left, ∃ (W : Z.Etale) (g : W ⟶ V) (w : W.left), R g ∧ g.left w = x := by
  have e := Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
    (P := @Etale) (Q := @Etale) Z le_rfl
  change R ∈ Z.smallGrothendieckTopology (P := @Etale) V ↔ _
  rw [e]
  refine (Scheme.mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale) V R).trans ?_
  constructor
  · intro h x
    obtain ⟨W, g, w, hg, -, hw⟩ := h x
    exact ⟨W, g, w, hg, hw⟩
  · intro h x
    obtain ⟨W, g, w, hg, hw⟩ := h x
    exact ⟨W, g, w, hg, inferInstance, hw⟩

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Base change of etale `Y`-schemes along `f : X ⟶ Y`. -/
def etPull : Y.Etale ⥤ X.Etale := MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) f

section Sheaves

end Sheaves

section Stalks

variable (Λ : Type u) [CommRing Λ]

/-- An isomorphism of points gives an isomorphism of the fibre functors on sheaves. -/
def ptIsoSheafFiber {Z : Scheme.{u}} {Φ₁ Φ₂ : (Z.smallEtaleTopology).Point} (e : Φ₁ ≅ Φ₂) :
    Φ₂.sheafFiber (A := ModuleCat.{u} Λ) ≅ Φ₁.sheafFiber where
  hom := e.hom.sheafFiber
  inv := e.inv.sheafFiber
  hom_inv_id := by
    rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.inv_hom_id,
      GrothendieckTopology.Point.Hom.sheafFiber_id]
  inv_hom_id := by
    rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.hom_inv_id,
      GrothendieckTopology.Point.Hom.sheafFiber_id]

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

section PullConst

end PullConst

variable {X : Scheme.{u}}

variable {Λ}

/-- The identity of `X` as an etale `X`-scheme. -/
def etId (X : Scheme.{u}) : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Tensor =====
section

/-!
# S4-EtSheaves, part 5: tensor products of etale sheaves

`EtSh Λ X` carries Mathlib's monoidal structure on sheaves (localisation of the pointwise tensor
product of presheaves; the small etale site has enough points, so sheafification is monoidal).
* stalks: `(F ⊗ G)_s ≅ F_s ⊗ G_s` (`stalkTensIso`);
* constant sheaves: `M_X ⊗ N_X ≅ (M ⊗ N)_X` (`constTensIso`);
* for an etale `g : U ⟶ X`, `g^*` is restriction along `etComp g : U.Etale ⥤ X.Etale`
  (`sheafifyPullIso`: `g^* ∘ sheafify ≅ sheafify ∘ restriction`, from uniqueness of left adjoints),
  hence `g^*(F ⊗ G) ≅ g^*F ⊗ g^*G` (`pullTensIso`);
* `IsLisse.tens`: lisse ⊗ lisse is lisse; `IsLocConst.tens` likewise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section Etale

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

/-- Composition with an etale `g : U ⟶ X`: etale `U`-schemes are etale `X`-schemes. -/
def etComp : U.Etale ⥤ X.Etale := MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale g)

end Etale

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

/-- An etale `X`-scheme `T` with a map `a : T ⟶ W` (over `X`) to `etComp g W` is etale over `U`. -/
def etLift {W : U.Etale} (T : X.Etale) (a : T.left ⟶ W.left) (ha : a ≫ W.hom ≫ g = T.hom) : U.Etale :=
  MorphismProperty.Over.mk ⊤ (a ≫ W.hom) (by
    have h1 : Etale ((a ≫ W.hom) ≫ g) := by
      rw [Category.assoc, ha]
      exact T.prop
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) (a ≫ W.hom) g
      (inferInstance : Etale g) h1)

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

instance etaleHom (V : X.Etale) : Etale V.hom := V.prop

variable {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

/-- `forget ⋙ uliftFunctor` reflects limits indexed by large categories (`Type (u+1)`): such a
limit of `Λ`-modules exists once its sections are `u`-small, which a limit cone in `Type (u+1)`
guarantees. This replaces `isSheaf_iff_isSheaf_forget` on the large etale site. -/
instance reflectsLimit_forgetUlift {J : Type (u + 1)} [Category.{u} J] (K : J ⥤ ModuleCat.{u} Λ) :
    ReflectsLimit K (forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u}) where
  reflects {c} hc := by
    have hp : Small.{u} ((forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u}).mapCone c).pt :=
      small_ulift _
    have : Small.{u} (K ⋙ forget (ModuleCat.{u} Λ)).sections :=
      @small_map _ _ hp ((Types.sectionsEquiv (K ⋙ forget (ModuleCat.{u} Λ))).trans
        (Types.isLimitEquivSections hc).symm)
    have : PreservesLimit K (forget (ModuleCat.{u} Λ)) :=
      preservesLimit_of_preserves_limit_cone (ModuleCat.HasLimits.limitConeIsLimit K)
        (Types.Small.limitConeIsLimit (K ⋙ forget _))
    have := reflectsLimit_of_reflectsIsomorphisms K
      (forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u})
    exact ⟨isLimitOfReflects _ hc⟩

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

/-- Chase-Harrison-Rosenberg elements: `∑ x_i y_i = 1` and `∑ x_i σ(y_i) = 0` for `σ ≠ 1`. -/
structure CHR {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B] {n : ℕ} (x y : Fin n → B) :
    Prop where
  one : ∑ i, x i * y i = 1
  ne : ∀ σ : G, σ ≠ 1 → ∑ i, x i * σ • y i = 0

section Pair

variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B]

/-- Trivial inertia at every maximal ideal: for `σ ≠ 1`, the elements `σ b - b` generate the unit ideal. -/
theorem one_mem_span_sub (hI : ∀ m : Ideal B, m.IsMaximal → m.inertia G = ⊥) {σ : G} (hσ : σ ≠ 1) :
    (1 : B) ∈ Ideal.span (Set.range fun b : B => σ • b - b) := by
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h)
  have hmem : σ ∈ m.inertia G := fun x => hle (Ideal.subset_span ⟨x, rfl⟩)
  rw [hI m hm, Subgroup.mem_bot] at hmem
  exact hσ hmem

/-- Reindex a finite family of pairs by `Fin n`. -/
theorem exists_fin_of_fintype {ι : Type*} [Fintype ι] (a b : ι → B) :
    ∃ (n : ℕ) (a' b' : Fin n → B), ∀ f : B → B → B, ∑ i, f (a' i) (b' i) = ∑ i, f (a i) (b i) := by
  classical
  let e := Fintype.equivFin ι
  exact ⟨Fintype.card ι, a ∘ e.symm, b ∘ e.symm, fun f => e.symm.sum_comp (fun i => f (a i) (b i))⟩

end Pair

section Trace

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
  [MulSemiringAction G B] [IsGaloisGroup G A B]

theorem smul_sum_smul (τ : G) (b : B) : τ • ∑ σ : G, σ • b = ∑ σ : G, σ • b := by
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl

end Trace

section Torsor

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

/-- The map `B ⊗_A B → Π_G B`, `b ⊗ b' ↦ (b σ(b'))_σ`. -/
def phi : B ⊗[A] B →ₐ[A] (G → B) :=
  Algebra.TensorProduct.productMap (Pi.constAlgHom A G B)
    (AlgHom.pi fun σ : G => MulSemiringAction.toAlgHom A B σ)

variable {A G} [Fintype G] {n : ℕ} {x y : Fin n → B}

/-- A left inverse of `phi`. -/
def psi (x y : Fin n → B) (f : G → B) : B ⊗[A] B := ∑ j, (∑ σ : G, σ • y j * f σ) ⊗ₜ[A] x j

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

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}}

/-- The element `m` as a map `Λ ⟶ M`. -/
abbrev elt {M : ModuleCat.{u} Λ} (m : M) : ModuleCat.of Λ Λ ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)

end Glue

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- `σ` as a ring endomorphism of `B`. -/
abbrev rh (σ : C.G) : C.B →+* C.B := MulSemiringAction.toRingHom C.G C.B σ

/-- `X = Spec A`. -/
abbrev SX (A : Type) [CommRing A] : Scheme := Spec (CommRingCat.of A)

/-- `Y = Spec B`. -/
abbrev SY : Scheme := Spec (CommRingCat.of C.B)

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_HomConst =====
section

/-!
# S4-EtSheaves, part 8: the internal Hom out of a constant sheaf

`Hom(M_X, G) ≅ Hom_Λ(M, G(-))` (`homConstIso`): over `V`, a map `M_V → G|_V` is the same as a map
from the constant presheaf (the sheafification unit restricts to a `J.W`-map on `V`, because
`etComp` is cocontinuous), and a map out of a constant presheaf on `Over V` is its value at the
terminal object `V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

variable (M : ModuleCat.{u} Λ) (G : EtSh Λ X)

/-- The constant presheaf `M` on `X.Etale`. -/
abbrev constPre : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ := (Functor.const _).obj M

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

end GeomPt

theorem iso_inv_eq_zero {A B : ModuleCat.{u} Λ} (e : A ≅ B) (n : B) : e.inv.hom n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg e.hom.hom h
    rwa [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply,
      map_zero] at this
  · rintro rfl
    exact map_zero _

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

end GeomPt

variable {X : Scheme.{u}}

/-- The Galois group `Gal(Ω/κ(x))` of the geometric point `geomPtAt x`. -/
abbrev Gal (x : X) := SeparableClosure (X.residueField x) ≃ₐ[X.residueField x] SeparableClosure (X.residueField x)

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

/-- **Residue field extensions of formally unramified morphisms locally of finite type are finite.** -/
theorem residueField_finite {X Y : Scheme.{u}} (f : X ⟶ Y) [FormallyUnramified f] [LocallyOfFiniteType f]
    (x : X) :
    letI : Algebra (Y.residueField (f.base x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
    Module.Finite (Y.residueField (f.base x)) (X.residueField x) := by
  algebraize [(f.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
  have : Algebra.EssFiniteType (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap f x
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact AlgebraicGeometry.FormallyUnramified.stalkMap f x
  have h : Module.Finite (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) := inferInstance
  have e : algebraMap (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) = (f.residueFieldMap x).hom := by
    ext r
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    rfl
  have h2 : (algebraMap (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.presheaf.stalk x))).Finite := RingHom.finite_algebraMap.2 h
  change RingHom.Finite (f.residueFieldMap x).hom
  rw [← e]
  exact h2

namespace GeomPt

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

theorem iso_inv_hom_apply {M N : ModuleCat Λ} (e : M ≅ N) (u : N) : e.hom.hom (e.inv.hom u) = u :=
  congrArg (fun φ => φ.hom u) e.inv_hom_id

theorem iso_hom_inv_apply {M N : ModuleCat Λ} (e : M ≅ N) (w : M) : e.inv.hom (e.hom.hom w) = w :=
  congrArg (fun φ => φ.hom w) e.hom_inv_id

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

/-- `K_U = maxUnram A K` embeds into the separably closed field `Ω` over `K`. -/
def emb : maxUnram A K →ₐ[K] Ω := IsSepClosed.lift

variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]

/-- An automorphism of `K_U/K` fixing a `K`-basis of a finite subextension fixes the subextension. -/
theorem mem_fixingSubgroup_of_basis (L : IntermediateField K (maxUnram A K)) [FiniteDimensional K L]
    (τ : Pi1 A K) (hτ : ∀ i, τ ((Module.finBasis K L i : L) : maxUnram A K) = (Module.finBasis K L i : L)) :
    τ ∈ L.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have h2 : y = ∑ i, (Module.finBasis K L).repr ⟨y, hy⟩ i • ((Module.finBasis K L i : L) : maxUnram A K) := by
    calc y = L.val ⟨y, hy⟩ := rfl
      _ = L.val (∑ i, (Module.finBasis K L).repr ⟨y, hy⟩ i • Module.finBasis K L i) := by
          rw [(Module.finBasis K L).sum_repr]
      _ = _ := by simp only [map_sum, map_smul, IntermediateField.coe_val]
  rw [h2, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, hτ i]

end Abstract

section Generic

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- The generic point `η = ⊥` of `Spec A`. -/
abbrev genPt : Spec (CommRingCat.of A) := (⊥ : PrimeSpectrum A)

end Generic

end GenBr

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GalGen =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`

For a finite Galois subextension `L ⊆ K_U` unramified over `A` and its cover `C = coverOf L`
(`B` = integral closure of `A` in `L`, `G = Gal(L/K)`), restriction is a hom `resL : π₁ = Gal(K_U/K) →* G`
(`resL_spec`). The embedding `K_U → κ(η)^sep` of `GenBr` gives a lift `lGen : Spec κ(η)^sep → Spec B` of the
generic geometric point `η̄` (`hlGen`), and for it `galFV = resL ∘ genToPi1` (`galFV_gen`). Hence the Galois
representation on `(F_V)_η̄` is `ρ ∘ resL ∘ genToPi1` (`stalkFVGen_galRep`): it factors through `π₁`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

theorem gam_algebraMap (a : A) :
    IntermediateField.inclusion (le_maxUnram A K L hL) (algebraMap (integralClosure A L) L (algebraMap A _ a)) =
      algebraMap K (maxUnram A K) (algebraMap A K a) := by
  rw [← IsScalarTower.algebraMap_apply A (integralClosure A L) L, IsScalarTower.algebraMap_apply A K L,
    AlgHom.commutes]

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_GalSurj =====
section

/-!
# S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf

For `π₁ = Pi1 A K = Gal(K_U/K)` and a finite unramified Galois `L ⊆ K_U` with cover `C = coverOf L`:
* `resL_surjective`, `isOpen_ker_resL`: restriction `resL : π₁ ↠ Gal(L/K)` is onto with open kernel;
* `exists_resL_ker_le`: every open subgroup of `π₁` contains `ker resL` for some such `L`;
* `factorRep`: a representation `ρ'` of `π₁` with `ker resL ≤ ker ρ'` factors as `ρ ∘ resL` (`factorRep_resL`);
* `isOpen_ker_piRep`: for every `G`-module `V`, the `π₁`-representation `ρ ∘ resL` has open kernel;
* **`exists_lisse_of_rep`**: a representation of `π₁` on a finite `Λ`-module with open kernel is, up to
  isomorphism of the stalk, the Galois representation on the generic stalk `(F_V)_η̄` of the lisse sheaf `F_V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]

variable {A K} (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

/-- The `π₁`-representation of `F_V` at the generic point: `ρ ∘ resL`. -/
abbrev piRep (ρ : Representation Λ (coverOf A K L hL).G V) : Representation Λ (Pi1 A K) V :=
  ρ.comp (resL A K L hL)

end RamanujanPetersson.EtSheaves.TorSec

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

theorem transcendental_xK : Transcendental (constField Fq F) (RR.xF Fq F) :=
  (transcendental_xF Fq F).extendScalars (constField Fq F)

/-- The separating element is the same over `Fq` and over `K`. -/
theorem xF_constField : RR.xF (constField Fq F) F = RR.xF Fq F := by
  show algebraMap (constField Fq F)[X] F X = _
  rw [algebraMap_polyK, aeval_X]

/-- **`F / K` is geometrically connected**: the full constant field of `F` over `K` is `K`. -/
theorem constField_K : constField (constField Fq F) F = ⊥ :=
  algebraicClosure.algebraicClosure_eq_bot Fq F

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CupDuality_KumPicDiv =====
section

/-!
# S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`

CB1 (`CoreB.divisible_Aℓ`) divides only the `l`-primary part. Here:
* `exists_pow_smul_of_torsion` (generic): in an abelian group whose `l`-primary part is `l`-divisible, a torsion element
  of a subgroup `H ⊇ G[l^∞]` is `l^n`-divisible inside `H`;
* `ofBar_mem_fixedBar`, **`torsion_PicBar0`**: `Pic⁰(X̄)` is torsion (each class lies in the finite `Pic⁰(X̄)^(π^m)`);
* **`pic0Bar_divisible`**, **`pic0K_divisible`**: every class of `Pic⁰(X̄)`, resp. of `Pic⁰(F̄ / k̄)`, is `l^n`-divisible.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

section Gen

end Gen

section Pic

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

include hk in
/-- **`Pic⁰(F̄ / k̄)` is `l^n`-divisible** (`l ∤ q`), transported along `Psi`. -/
theorem pic0K_divisible (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (n : ℕ) :
    ∀ x ∈ Pic0K (kbar Fq Ω) (Fbar Fq F Ω), ∃ z, l ^ n • z = x := by
  intro x hx
  have h0 : (Psi Fq F Ω hk).symm x ∈ PicBar0 Ω hk := by
    rw [mem_PicBar0, degBar_Psi_symm]
    exact (mem_Pic0K _ _).1 hx
  obtain ⟨z, -, hz⟩ := pic0Bar_divisible Fq F Ω hk l hlq n _ h0
  exact ⟨Psi Fq F Ω hk z, by rw [← map_nsmul, hz, AddEquiv.apply_symm_apply]⟩

end Pic

end RamanujanPetersson.CupDuality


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

/-- The adjunction map on `Ext`: `e ↦ mk₀ η_A ∘ R(e)`. -/
def extAdjMap (A : C) (B : D) (n : ℕ) : Ext (L.obj A) B n →+ Ext A (R.obj B) n where
  toFun e := (Ext.mk₀ (adj.unit.app A)).comp (e.mapExactFunctor R) (zero_add n)
  map_zero' := by simp [Ext.mapExactFunctor_zero]
  map_add' x y := by simp [Ext.mapExactFunctor_add]

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_LiftSch =====
section

/-!
# S4-EtSheaves, part 18: base change along a closed immersion is cover dense

Let `i : Z ⟶ X` be a closed immersion. Every etale `Z`-scheme `W` is covered by images of
base changes `V ×_X Z` of etale `X`-schemes `V`. Around a point `w` of `W`: choose an affine
chart `Spec A ⟶ X`, so `Z ∩ Spec A = Spec (A ⧸ I)`; an affine chart `Spec B` of `W` over it; a
standard etale localisation `B_g` at `w` (`Algebra.IsEtaleAt.exists_isStandardEtale`); lift it to
a standard etale `A`-algebra `P` with `B_g ≃ (A ⧸ I) ⊗[A] P` (`exists_lift_standardEtale`) and
take `V = Spec P`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Local

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  {A : Type u} [CommRing A] (e : Spec (.of A) ⟶ X) [IsOpenImmersion e]
  (I : Ideal A) (eR : pullback e i ≅ Spec (.of (A ⧸ I)))
  (hfst : pullback.fst e i =
    eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))))
  (P : StandardEtalePair A)

/-- `Spec P ⟶ Spec A ⟶ X`. -/
abbrev hP : Spec (.of P.Ring) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap A P.Ring)) ≫ e

end Local

section Global

end Global

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_Coh =====
section

/-!
# S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf

`H Λ F n := Ext^n(Λ_X, F)` in `EtSh Λ X` (a Grothendieck abelian category, so `Ext` exists and
there are enough injectives). Long exact sequences in `F` are Mathlib's
`Ext.covariant_sequence_exact₁/₂/₃` (E0Probe amendment A7).

Comparisons (via `extAdjEquiv`):
* `closedH`: for a closed immersion `i : Z ⟶ X`, `H^n(X, i_* G) ≃ H^n(Z, G)`;
* `openH`: for an open immersion `j : U ⟶ X`, `Ext^n_X(j_! Λ_U, F) ≃ H^n(U, F|_U)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe w v u

section ExtIso

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Precomposition with an isomorphism `A ≅ A'` identifies `Ext A' B n` with `Ext A B n`. -/
def extIsoLeft {A A' : C} (e : A ≅ A') (B : C) (n : ℕ) : Ext A' B n ≃+ Ext A B n where
  toFun x := (Ext.mk₀ e.hom).comp x (zero_add n)
  invFun x := (Ext.mk₀ e.inv).comp x (zero_add n)
  left_inv x := by simp [Ext.mk₀_id_comp]
  right_inv x := by simp [Ext.mk₀_id_comp]
  map_add' x y := by simp [Ext.comp_add]

theorem extIsoLeft_apply {A A' : C} (e : A ≅ A') (B : C) (n : ℕ) (x : Ext A' B n) :
    extIsoLeft e B n x = (Ext.mk₀ e.hom).comp x (zero_add n) :=
  rfl

/-- Postcomposition with an isomorphism `B ≅ B'` identifies `Ext A B n` with `Ext A B' n`. -/
def extIsoRight (A : C) {B B' : C} (e : B ≅ B') (n : ℕ) : Ext A B n ≃+ Ext A B' n where
  toFun x := x.comp (Ext.mk₀ e.hom) (add_zero n)
  invFun x := x.comp (Ext.mk₀ e.inv) (add_zero n)
  left_inv x := by
    dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  right_inv x := by
    dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
  map_add' x y := by simp [Ext.add_comp]

theorem extIsoRight_apply (A : C) {B B' : C} (e : B ≅ B') (n : ℕ) (x : Ext A B n) :
    extIsoRight A e n x = x.comp (Ext.mk₀ e.hom) (add_zero n) :=
  rfl

end ExtIso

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

/-- Two `K`-embeddings of a field `L` into a normal extension `Ω/K` differ by an automorphism of `Ω`. -/
theorem exists_algEquiv_comp {K L Ω : Type u} [Field K] [Field L] [Field Ω] [Algebra K Ω] [Normal K Ω]
    (φ : K →+* L) (ψ₁ ψ₂ : L →+* Ω) (h₁ : ψ₁.comp φ = algebraMap K Ω) (h₂ : ψ₂.comp φ = algebraMap K Ω) :
    ∃ σ : Ω ≃ₐ[K] Ω, ∀ t : L, σ (ψ₁ t) = ψ₂ t := by
  letI : Algebra K L := φ.toAlgebra
  letI : Algebra L Ω := ψ₁.toAlgebra
  haveI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun h₁ r).symm
  let ϕ : L →ₐ[K] Ω := { toRingHom := ψ₂, commutes' := fun r => RingHom.congr_fun h₂ r }
  exact ⟨AlgEquiv.ofBijective (ϕ.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _),
    fun t => ϕ.liftNormal_commutes Ω t⟩

/-- A finite separable field extension gives an etale morphism of spectra. -/
theorem etale_specMap_field (K E : Type u) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] : Etale (Spec.map (CommRingCat.ofHom (algebraMap K E))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2
    ⟨Algebra.FormallyEtale.of_isSeparable K E, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩)

/-- **The residue field extension of an etale morphism is etale** (finite separable). -/
theorem etale_residueFieldMap {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (x : X) :
    Etale (Spec.map (f.residueFieldMap x)) := by
  algebraize [(f.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
  have : Algebra.EssFiniteType (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap f x
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact AlgebraicGeometry.FormallyUnramified.stalkMap f x
  have e : algebraMap (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) = (f.residueFieldMap x).hom := by
    ext r
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    rfl
  have h2 : (algebraMap (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.presheaf.stalk x))).Etale := RingHom.etale_algebraMap.2
    ⟨Algebra.FormallyEtale.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  rw [e] at h2
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).2 h2

/-- A scheme isomorphic to the spectrum of a residue field has one point. -/
theorem subsingleton_of_isIso {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] : Subsingleton X :=
  ⟨fun y z => by
    rw [← Scheme.inv_hom_apply (asIso (X.fromSpecResidueField x0)) y,
      ← Scheme.inv_hom_apply (asIso (X.fromSpecResidueField x0)) z,
      Subsingleton.elim ((asIso (X.fromSpecResidueField x0)).inv y) ((asIso (X.fromSpecResidueField x0)).inv z)]⟩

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

/-- Equivariant maps on the fibre over `U`. -/
def eqSub (U : X.Etale) : Submodule Λ (Φ.fiber.obj U → M) where
  carrier := {β | ∀ (σ : Γ) (a : Φ.fiber.obj U), β ((act σ).app U a) = ρ σ (β a)}
  add_mem' {β γ} hβ hγ σ a := by
    simp only [Set.mem_setOf_eq] at hβ hγ
    simp only [Pi.add_apply, hβ σ a, hγ σ a, map_add]
  zero_mem' σ a := by simp
  smul_mem' c β hβ σ a := by
    simp only [Set.mem_setOf_eq] at hβ
    simp only [Pi.smul_apply, hβ σ a, map_smul]

section Unit

end Unit

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_P1Exc =====
section

/-!
# S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)

General facts:
* `Hmap_zero_injective`: `H^0(X, -)` sends monomorphisms to injections; so `extO` is injective in degree 0.
* `cutUnivIso : cut univ F ≅ F`; `cutRangeIso i F : cut (range i) F ≅ i_* i^* F` for a closed immersion `i`
  (from the EtSheaves cut sequence), hence `hcRangeEquiv : H^n_c(range i, F) ≃+ H^n(Z, i^* F)`.
* The point scheme `Spec κ(y)` of a point `y`: `Spec κ(y) ⟶ Spec κ(y)`'s residue map is an isomorphism and
  `κ(pt) ≅ κ(y)`; for `κ(y)` algebraically closed, `H^(n+1)(Spec κ(y), -) = 0` (`H_ptOf_eq_zero`), so
  `H^(n+1)_c({y}, F) = 0` for every closed point `y` with algebraically closed residue field (`hc_closedPt_eq_zero`).

On `P^1_K` (`K` algebraically closed), with `S = univ` and `O = A^1 = D₊(X₀)` (`S \ O = {∞}`), the excision sequence
gives: `extO : H^m_c(A^1 ⊆ P^1, F) → H^m(P^1, cut univ F)` is bijective for `m ≥ 2`, surjective for `m = 1` and
injective for `m = 0` (`P1.extO_bijective`, `P1.extO_one_surjective`, `extO_zero_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section General

section Closed

end Closed

end General

section Point

variable {Y : Scheme.{u}} (y : Y)

/-- The point of `Spec κ(y)`. -/
abbrev ptOf : Spec (Y.residueField y) := default

instance isClosedImmersion_ptOf :
    IsClosedImmersion ((Spec (Y.residueField y)).fromSpecResidueField (ptOf y)) := by
  rw [← isClosed_singleton_iff_isClosedImmersion]
  have h : ({ptOf y} : Set (Spec (Y.residueField y))) = Set.univ :=
    Set.eq_univ_of_forall fun z => Subsingleton.elim z _
  rw [h]
  exact isClosed_univ

instance surjective_ptOf : Surjective ((Spec (Y.residueField y)).fromSpecResidueField (ptOf y)) :=
  ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩

instance isIso_ptOf : IsIso ((Spec (Y.residueField y)).fromSpecResidueField (ptOf y)) :=
  isIso_of_isClosedImmersion_of_surjective _

/-- `κ(y) ≅ κ(pt)` for the point of `Spec κ(y)`. -/
def ptResidueIso : Y.residueField y ≅ (Spec (Y.residueField y)).residueField (ptOf y) :=
  (Spec.fullyFaithful.preimageIso (X := Opposite.op ((Spec (Y.residueField y)).residueField (ptOf y)))
    (Y := Opposite.op (Y.residueField y))
    (asIso ((Spec (Y.residueField y)).fromSpecResidueField (ptOf y)))).unop

instance isAlgClosed_ptOf [IsAlgClosed (Y.residueField y)] :
    IsAlgClosed ((Spec (Y.residueField y)).residueField (ptOf y)) :=
  IsAlgClosed.of_ringEquiv _ _ (ptResidueIso y).commRingCatIsoToRingEquiv

end Point

section P1

end P1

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

/-- Two embeddings of a field into a normal extension are conjugate. -/
theorem exists_conj {F L Ω : Type*} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω] [Normal F Ω]
    (f f' : L →ₐ[F] Ω) : ∃ τ : Ω ≃ₐ[F] Ω, ∀ t, τ (f t) = f' t := by
  let χ : f.fieldRange ≃ₐ[F] f'.fieldRange := f.equivFieldRange.symm.trans f'.equivFieldRange
  refine ⟨χ.liftNormal Ω, fun t => ?_⟩
  have h := AlgEquiv.liftNormal_commutes χ Ω (f.equivFieldRange t)
  have e2 : χ (f.equivFieldRange t) = f'.equivFieldRange t := by
    simp only [χ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rw [e2] at h
  exact h

section Phi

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

theorem map_ptResidueIso_hom {Y : Scheme.{0}} (y : Y) :
    Spec.map (ptResidueIso y).hom = (Spec (Y.residueField y)).fromSpecResidueField (ptOf y) :=
  Spec.fullyFaithful.map_preimage _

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

open Classical in
/-- The obstruction `σ ↦ ι⁻¹(σ m - m)` (zero when `σ m - m ∉ ι(MN)`). -/
def obs (m : MI) (σ : G) : MN := if h : ∃ n, ι n = ρ σ m - m then h.choose else 0

variable {ρ ι}

theorem adm_of {p : MI →ₗ[Λ] MQ} (hex : ∀ y, p y = 0 → ∃ x, ι x = y) {m : MI} {σ : G}
    (h : p (ρ σ m) = p m) : ∃ n, ι n = ρ σ m - m :=
  hex _ (by rw [map_sub, h, sub_self])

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

/-- The Kummer polynomial `X^N - u`. -/
def kumPoly (N : ℕ) (u : B) : B[X] := X ^ N - C u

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

/-- `Spec B` as an étale `Spec A`-scheme. -/
def specEt (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] : (Spec (CommRingCat.of A)).Etale :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance))

section Sheaves

end Sheaves

end RamanujanPetersson.EtCompact.LT

end

end

-- ===== S4.Def_RP_EtCompact_StdSub =====
section

/-!
# S4-EtCompact, B1a: standard étale subalgebras of a separable closure

`A` an integrally closed domain with fraction field `K`, `Ω/K` separable (an `A`-algebra through `K`).
* `pair θ hθ s`: the standard étale pair `(minpoly A θ, s · (minpoly A θ)')`, `hasMap`, **`lift_injective`**:
  its algebra `A[X][1/g]/(f)` embeds into `Ω` by `X ↦ θ`; `sub` its image, `etale_sub`;
* `eq_bot_of_comap`: in an `A`-subalgebra of `Ω` the only ideal over `(0) ⊆ A` is `⊥`;
* **`exists_sub`**: every finite `T ⊆ Ω` lies in an étale `A`-subalgebra `S ⊆ Ω` whose only prime over `(0)` is `⊥`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.StdSub

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

variable (K) in
include K in
theorem algebraMap_injective : Function.Injective (algebraMap A Ω) := by
  rw [IsScalarTower.algebraMap_eq A K Ω]
  exact (algebraMap K Ω).injective.comp (IsFractionRing.injective A K)

variable (K) in
theorem isAlgebraic_A [Algebra.IsAlgebraic K Ω] (x : Ω) : IsAlgebraic A x :=
  (IsFractionRing.isAlgebraic_iff A K Ω).2 (Algebra.IsAlgebraic.isAlgebraic x)

/-- The standard étale pair `(minpoly A θ, C s * (minpoly A θ)')`. -/
def pair (θ : Ω) (hθ : IsIntegral A θ) (s : A) : StandardEtalePair A where
  f := minpoly A θ
  monic_f := minpoly.monic hθ
  g := C s * derivative (minpoly A θ)
  cond := ⟨C s, 0, 1, by ring⟩

variable [IsIntegrallyClosed A]

variable (A) in
/-- Clearing denominators: `b • aeval θ P = aeval θ Q` with `Q ∈ A[X]`. -/
theorem exists_clear (θ : Ω) (P : K[X]) : ∃ b : A, b ≠ 0 ∧ ∃ Q : A[X], algebraMap A Ω b * aeval θ P = aeval θ Q := by
  obtain ⟨b, hb, hbP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) P
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors A) P, ?_⟩
  rw [← aeval_map_algebraMap K θ (IsLocalization.integerNormalization (nonZeroDivisors A) P), hbP,
    Algebra.smul_def, map_mul, Polynomial.algebraMap_apply, aeval_C, IsScalarTower.algebraMap_apply A K Ω]

end RamanujanPetersson.EtCompact.StdSub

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

/-- A morphism `Spec K ⟶ W` from a field is `Spec α ≫ (Spec κ(w) → W)` with `w` its image point. -/
theorem eq_specMap {K : Type u} [Field K] {W : Scheme.{u}} (l : Spec (CommRingCat.of K) ⟶ W) :
    l = Spec.map (W.descResidueField (Scheme.stalkClosedPointTo l)) ≫
      W.fromSpecResidueField (l (IsLocalRing.closedPoint K)) :=
  ((Scheme.SpecToEquivOfField K W).left_inv l).symm

end Trans

end RamanujanPetersson.EtSheaves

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

theorem aeval_mk (𝔭 : Ideal S) (x : S) (p : B[X]) :
    aeval (Ideal.Quotient.mk 𝔭 x) p = Ideal.Quotient.mk 𝔭 (aeval x p) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk B, aeval_algHom_apply]

theorem algebraMap_quot_injective (𝔭 : Ideal S) (h𝔭 : 𝔭.comap (algebraMap B S) = ⊥) :
    Function.Injective (algebraMap B (S ⧸ 𝔭)) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hb' : algebraMap B S b ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.mk_algebraMap]
    exact hb
  have hb'' : b ∈ 𝔭.comap (algebraMap B S) := hb'
  rw [h𝔭] at hb''
  exact Ideal.mem_bot.1 hb''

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

open Classical in
/-- A chosen element of `p \ q` when `p ⊄ q` (and `1` otherwise). -/
def sep (q p : Ideal S) : S :=
  if h : ¬ p ≤ q then Classical.choose (SetLike.not_le_iff_exists.1 h) else 1

omit [IsDomain B] [IsIntegrallyClosed B] in
/-- The noetherian hypothesis holds when `B` is noetherian. -/
theorem isNoetherianRing (P : StandardEtalePresentation B S) [IsNoetherianRing B] : IsNoetherianRing S := by
  have : Algebra.IsStandardEtale B S := ⟨⟨P⟩⟩
  exact Algebra.FiniteType.isNoetherianRing B S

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

/-- The automorphism `τ ⊗ 1` of `B ⊗[A] R'`. -/
abbrev tauT (τ : B ≃ₐ[A] B) : B ⊗[A] R' ≃ₐ[A] B ⊗[A] R' :=
  Algebra.TensorProduct.congr τ AlgEquiv.refl

/-- Minimal primes of a flat algebra over a domain lie over `(0)`. -/
theorem comap_eq_bot_of_mem_minimalPrimes {B S : Type*} [CommRing B] [IsDomain B] [CommRing S]
    [Algebra B S] [Module.Flat B S] {𝔭 : Ideal S} (h𝔭 : 𝔭 ∈ minimalPrimes S) :
    𝔭.comap (algebraMap B S) = ⊥ := by
  rw [eq_bot_iff]
  intro b hb
  rw [Ideal.mem_comap] at hb
  rw [Ideal.mem_bot]
  by_contra hb0
  have hreg : IsSMulRegular S b :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hb0)
  have hnz : algebraMap B S b ∈ nonZeroDivisors S := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    refine hreg ?_
    show b • x = b • (0 : S)
    rw [smul_zero, Algebra.smul_def, mul_comm, hx]
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔭) hb hnz

end RamanujanPetersson.EtSheaves.InertiaFix

end

end

-- ===== S4.Def_RP_EtSheaves_FibreNe =====
section

/-!
# S4-EtSheaves, O10c part 2b: a prime of `B ⊗[A] R'` containing `Q ⊗ 1`

If `Q ⊂ B` and `u ⊂ R'` are primes over the same prime of `A`, then `(B ⧸ Q) ⊗[A ⧸ P] (R' ⧸ u)` is
nonzero (tensor product of two domains over a common subring), so `Q ⊗ 1` lies in a prime of
`B ⊗[A] R'`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves.FibreNe

variable {A B R' : Type*} [CommRing A] [CommRing B] [CommRing R'] [Algebra A B] [Algebra A R']

/-- HEADLINE: primes over a common prime of `A` give a prime of `B ⊗[A] R'` containing `Q ⊗ 1`. -/
theorem exists_prime_tmul (Q : Ideal B) [Q.IsPrime] (u : Ideal R') [u.IsPrime]
    (h : u.comap (algebraMap A R') = Q.comap (algebraMap A B)) :
    ∃ 𝔮 : Ideal (B ⊗[A] R'), 𝔮.IsPrime ∧ ∀ b ∈ Q, b ⊗ₜ[A] (1 : R') ∈ 𝔮 := by
  obtain ⟨P, hP⟩ : ∃ P : Ideal A, P = Q.comap (algebraMap A B) := ⟨_, rfl⟩
  haveI : Q.LiesOver P := ⟨hP⟩
  haveI : u.LiesOver P := ⟨hP.trans h.symm⟩
  haveI : Nontrivial ((B ⧸ Q) ⊗[A ⧸ P] (R' ⧸ u)) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain (A ⧸ P) (B ⧸ Q) (R' ⧸ u)
      (FaithfulSMul.algebraMap_injective _ _) (FaithfulSMul.algebraMap_injective _ _)
  letI : CompatibleSMul (A ⧸ P) A (B ⧸ Q) (R' ⧸ u) := CompatibleSMul.isScalarTower
  let φ : B ⊗[A] R' →ₐ[A] (B ⧸ Q) ⊗[A ⧸ P] (R' ⧸ u) :=
    (Algebra.TensorProduct.mapOfCompatibleSMul (A ⧸ P) A A (B ⧸ Q) (R' ⧸ u)).comp
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A Q) (Ideal.Quotient.mkₐ A u))
  obtain ⟨M, hM⟩ := Ideal.exists_maximal ((B ⧸ Q) ⊗[A ⧸ P] (R' ⧸ u))
  refine ⟨M.comap φ, Ideal.comap_isPrime _ _, fun b hb => ?_⟩
  have hb0 : Ideal.Quotient.mk Q b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
  rw [Ideal.mem_comap]
  have e : φ (b ⊗ₜ 1) = 0 := by
    simp only [φ, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, hb0,
      TensorProduct.zero_tmul, map_zero]
  rw [e]
  exact M.zero_mem

end RamanujanPetersson.EtSheaves.FibreNe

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

/-- A root `θ` of `f` with `f'(θ) ≠ 0` is separable. -/
theorem isSeparable_root {L E : Type*} [Field L] [Field E] [Algebra L E] (θ : E) (f : L[X])
    (hf : aeval θ f = 0) (hf' : aeval θ (derivative f) ≠ 0) : IsSeparable L θ := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf'
  have hint : IsIntegral L θ := isAlgebraic_iff_isIntegral.mp ⟨f, hf0, hf⟩
  obtain ⟨h, hh⟩ := minpoly.dvd L θ hf
  show (minpoly L θ).Separable
  rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hd
  apply hf'
  rw [hh, derivative_mul, hd, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

/-- Embed a separable `E/K` into a separably closed normal `Ω/K` and extend `σ ∈ Aut(E/K)`. -/
theorem exists_lift_aut {K E Ω : Type*} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]
    [Algebra.IsSeparable K E] [IsSepClosed Ω] [Normal K Ω] (σ : E ≃ₐ[K] E) :
    ∃ j : E →ₐ[K] Ω, ∃ τ : Ω ≃ₐ[K] Ω, ∀ e, τ (j e) = j (σ e) := by
  let j : E →ₐ[K] Ω := IsSepClosed.lift
  letI : Algebra E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower K E Ω := IsScalarTower.of_algebraMap_eq (fun k => (j.commutes k).symm)
  exact ⟨j, σ.liftNormal Ω, fun e => σ.liftNormal_commutes Ω e⟩

variable {A K L B R' : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
  [CommRing R'] [Algebra A R']

/-- The function field `Frac (S ⧸ 𝔭)` of the branch `𝔭` of `S = B ⊗[A] R'`. -/
abbrev Fld (𝔭 : Ideal (B ⊗[A] R')) [𝔭.IsPrime] : Type _ := FractionRing (B ⊗[A] R' ⧸ 𝔭)

end RamanujanPetersson.EtSheaves.InertiaLift

end

end

-- ===== S4.Def_RP_EtSheaves_UnramKer =====
section

/-!
# S4-EtSheaves, O10c part 5a: open kernel of a lisse Galois representation; ranges of normal embeddings

* `isOpen_ker_galRep`: for lisse `F`, the kernel of `Gal(κ(x)^sep/κ(x)) → Aut(F_x̄)` is open (finite stalk, each
  generator has an open stabilizer).
* `mem_fieldRange_of_normal`: two embeddings of a normal extension have the same range.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- Two embeddings of a normal extension `E/F` into `M` have the same range. -/
theorem mem_fieldRange_of_normal {F E M : Type*} [Field F] [Field E] [Field M] [Algebra F E] [Algebra F M]
    [Normal F E] (f g : E →ₐ[F] M) (x : E) : f x ∈ g.fieldRange := by
  let e := g.equivFieldRange
  have : Normal F g.fieldRange := Normal.of_algEquiv e
  rw [← AlgHom.fieldRange_of_normal (f.comp e.symm.toAlgHom)]
  refine ⟨e x, ?_⟩
  show f (e.symm (e x)) = f x
  rw [AlgEquiv.symm_apply_apply]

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

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- Points of `T ×_X Spec κ(x)` are determined by their image in `T` (`Spec κ(x) ⟶ X` is a preimmersion). -/
theorem fst_injective {X T : Scheme.{0}} (x : X) (f : T ⟶ X) :
    Function.Injective (pullback.fst f (X.fromSpecResidueField x)) :=
  (pullback.fst f (X.fromSpecResidueField x)).isEmbedding.injective

theorem fst_over {X T : Scheme.{0}} (x : X) (f : T ⟶ X) (a : ↥(pullback f (X.fromSpecResidueField x))) :
    f (pullback.fst f (X.fromSpecResidueField x) a) = x := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

end Spec

end SgUnit

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GlobQ =====
section

/-!
# S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)

`A` a domain, `g = gen A`, `Ω = κ(η)^sep`, `ι : Ns ⟶ I`, `p : I ⟶ Q` on `Spec κ(η)` with `ι ≫ p = 0`, exact on
stalks, `I` injective, `Gal` trivial on `Ns_x̄`, `d • Ns_x̄ = 0`, `d` a unit of `A`, `ζ ∈ Ω` a primitive `d`-th root
fixed by `Gal`. For `π ≠ 0` in `A` and `r ∈ Ns_x̄`:

* `ϖ ^ d = π`, the character `σ ↦ (dlog(σϖ/ϖ)).val • r` (additive, open kernel), its twist lift `m ∈ I_x̄`;
* `alpha y₀ : Λ_Y ⟶ Q` (stalk `1 ↦ y₀` for a fixed `y₀`), `aMap y₀ := uC g ≫ g_* alpha : Λ_{Spec A} ⟶ g_* Q`;
* **`exists_globQ`**: a global `a : Λ ⟶ g_* Q` whose germs are all `p m`, and `a ≫ c` vanishes near every point of
  `D(π)` for every `c` killing `g_* p` (local triviality over `A[1/π]` with the unit `π`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GlobQ

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer
  RamanujanPetersson.EtCompact.LT

theorem val_add_nsmul {M : Type*} [AddCommGroup M] {d : ℕ} [NeZero d] {r : M} (hr : d • r = 0) (a b : ZMod d) :
    (a + b).val • r = a.val • r + b.val • r := by
  rw [ZMod.val_add, ← nsmul_eq_mod_nsmul _ hr, add_nsmul]

section Char

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {d : ℕ} [NeZero d] {ζ : Ω} (hζ : IsPrimitiveRoot ζ d)
  (hζG : ∀ σ : Ω ≃ₐ[K] Ω, σ ζ = ζ) {ϖ : Ω} (hϖ0 : ϖ ≠ 0) (hϖ : ∀ σ : Ω ≃ₐ[K] Ω, σ (ϖ ^ d) = ϖ ^ d)
include hζG hϖ0 hϖ

theorem dlog_mul (σ τ : Ω ≃ₐ[K] Ω) :
    dlog hζ ((σ * τ) ϖ / ϖ) = dlog hζ (σ ϖ / ϖ) + dlog hζ (τ ϖ / ϖ) := by
  have hα : Units.mk0 ϖ hϖ0 ∈ rad (⊤ : Subgroup (Ω ≃ₐ[K] Ω)) d := fun σ _ => hϖ σ
  exact kchar_mul hζ (fun σ _ => hζG σ) hα ⟨σ, Subgroup.mem_top σ⟩ ⟨τ, Subgroup.mem_top τ⟩

end Char

section Alpha

end Alpha

section Main

end Main

end RamanujanPetersson.EtCompact.GlobQ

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

/-- Extra codegeneracies of a cosimplicial module: `h_n : X[n+1] ⟶ X[n]` with `δ₀ ≫ h = 𝟙` and
`δ_{j+1} ≫ h = h ≫ δ_j`. -/
structure ExtraCodeg where
  h : ∀ n : ℕ, X.obj ⦋n + 1⦌ ⟶ X.obj ⦋n⦌
  h_δ₀ : ∀ n : ℕ, X.δ (n := n) 0 ≫ h n = 𝟙 _
  h_δ_succ : ∀ (n : ℕ) (j : Fin (n + 2)), X.δ (n := n + 1) j.succ ≫ h (n + 1) = h n ≫ X.δ j

variable {X}

theorem d_eq (m : ℕ) : ((alternatingCofaceMapComplex (ModuleCat.{v} Λ)).obj X).d m (m + 1) =
    AlternatingCofaceMapComplex.objD X m :=
  CochainComplex.of_d (fun n => X.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD X) m

end Htpy

section Fib

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C] (P : C ⥤ Type w)
  [PreservesFiniteLimits P] {V W : C} (f : V ⟶ W)

/-- The limit cone of a finite wide pullback stays a limit after `P`. -/
def fibLim (n : ℕ) :
    IsLimit (P.mapCone (limit.cone
      (WidePullbackShape.wideCospan W (fun _ : Fin (n + 1) => V) (fun _ => f)))) :=
  isLimitOfPreserves P (limit.isLimit _)

theorem δ_π {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (Arrow.mk f).cechNerve.δ i ≫ WidePullback.π (fun _ : Fin (n + 1) => f) j =
      WidePullback.π (fun _ : Fin (n + 2) => f) (i.succAbove j) := by
  exact WidePullback.lift_π ..

theorem δ_base {n : ℕ} (i : Fin (n + 2)) :
    (Arrow.mk f).cechNerve.δ i ≫ WidePullback.base (fun _ : Fin (n + 1) => f) =
      WidePullback.base (fun _ : Fin (n + 2) => f) := by
  exact WidePullback.lift_base ..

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

end Transfer

section Sky

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A point of a site is surjective on fibres along a covering arrow. -/
theorem fiber_map_surjective (Φ : J.Point) {V W : C} (f : V ⟶ W)
    (hf : Sieve.ofArrows _ (fun _ : Unit => f) ∈ J W) : Function.Surjective (Φ.fiber.map f) := by
  intro x
  obtain ⟨Z, g, hg, z, rfl⟩ := Φ.jointly_surjective _ hf x
  obtain ⟨Z', h, g', ⟨i⟩, rfl⟩ := hg
  exact ⟨Φ.fiber.map h z, by rw [← Functor.map_comp_apply]⟩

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

/-- A surjective arrow of the small etale site is a covering. -/
theorem cover_of_surjective {Y : Scheme.{u}} {V W : Y.Etale} (f : V ⟶ W) (hf : Function.Surjective f.left) :
    Sieve.ofArrows _ (fun _ : Unit => f) ∈ Y.smallEtaleTopology W := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨(), hf y⟩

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

/-- Dropping the last factor of a wide pullback. -/
abbrev dropLast (n : ℕ) :
    widePullback W (fun _ : Fin (n + 2) => V) (fun _ => f) ⟶
      widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f) :=
  WidePullback.lift (WidePullback.base _) (fun j => WidePullback.π _ j.castSucc)
    (fun _ => WidePullback.π_arrow _ _)

instance isIso_π_zero : IsIso (WidePullback.π (fun _ : Fin 1 => f) 0) :=
  ⟨⟨WidePullback.lift f (fun _ => 𝟙 V) (fun _ => Category.id_comp _), by
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [Subsingleton.elim j 0, Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, WidePullback.lift_base, WidePullback.π_arrow, Category.id_comp], by
    rw [WidePullback.lift_π]⟩⟩

end Gen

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

theorem objD_zero {C : Type*} [Category C] [Preadditive C] (X : CosimplicialObject C) :
    AlternatingCofaceMapComplex.objD X 0 = X.δ 0 - X.δ 1 := by
  simp [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two, sub_eq_add_neg]

theorem exactAt_iff_elt {Λ : Type u} [CommRing Λ] (K : CochainComplex (ModuleCat.{u} Λ) ℕ) (n : ℕ) :
    K.ExactAt (n + 1) ↔ ∀ x : K.X (n + 1), (K.d (n + 1) (n + 2)).hom x = 0 →
      ∃ y : K.X n, (K.d n (n + 1)).hom y = x := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  rfl

section Nerve0

end Nerve0

section Sec

end Sec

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

/-- Etale morphisms are locally quasi-finite. -/
instance etale_lqf {X Z : Scheme.{u}} (f : X ⟶ Z) [Etale f] : LocallyQuasiFinite f where
  quasiFinite_appLE {U} hU {V} hV e := by
    have h := f.etale_appLE hU hV e
    algebraize [(f.appLE U V e).hom]
    exact (inferInstance : Algebra.QuasiFinite Γ(Z, U) Γ(X, V))

section Fib

end Fib

section Germ

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

omit F in
theorem pi_ext {ι : Type u} {M : ModuleCat.{u} Λ} (z z' : (∏ᶜ fun _ : ι => M : ModuleCat.{u} Λ))
    (h : ∀ i, (Pi.π (fun _ : ι => M) i).hom z = (Pi.π (fun _ : ι => M) i).hom z') : z = z' :=
  Concrete.limit_ext (Discrete.functor fun _ : ι => M) z z' fun j => h j.as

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

/-- A representation is **discrete** if every vector has an open stabiliser. -/
def IsDiscreteRep (ρ : Representation Λ G M) : Prop :=
  ∀ m : M, ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ σ ∈ H, ρ σ m = m

variable {ρ : Representation Λ G M}

variable (ρ) in
/-- The `G`-orbits of the values of `f`. -/
def orbVals (f : G × G → M) : Set M := ⋃ v ∈ Set.range f, Set.range fun σ : G => ρ σ v

end Fin

/-- **`HypL ℓ Gal(L^sep/L)`** for a `C₁` field `L` with a primitive `ℓ`-th root of unity. -/
theorem hypL_gal (L : Type*) [Field L] (hC1 : IsC1 L) (l : ℕ) [Fact l.Prime] (hl : (l : L) ≠ 0) {ζ : L}
    (hζ : IsPrimitiveRoot ζ l) : HypL l (SeparableClosure L ≃ₐ[L] SeparableClosure L) := by
  refine hypL_of_field l hζ (fun E hE => by have := hE; exact hC1.of_algebraic) ?_
  intro E L' _ _ _ b _
  refine ⟨1, one_ne_zero, ?_⟩
  have : NeZero ((l : SeparableClosure L)) := ⟨by
    rw [← map_natCast (algebraMap L (SeparableClosure L))]
    exact (_root_.map_ne_zero _).2 hl⟩
  obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq (((b : L') : SeparableClosure L)) l
  exact ⟨y, by rw [map_one, one_mul, hy]⟩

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

/-- The co-induced module `{f : G → X | f (h g) = σ h (f g)}`. -/
def sub : Submodule Λ (G → X) where
  carrier := {f | ∀ (h : H) (g : G), f (h * g) = σ h (f g)}
  add_mem' := by
    intro f f' hf hf' h g
    simp only [Pi.add_apply]
    rw [hf h g, hf' h g, map_add]
  zero_mem' := by
    intro h g
    simp
  smul_mem' := by
    intro c f hf h g
    simp only [Pi.smul_apply]
    rw [hf h g, map_smul]

/-- `unitFun x g = σ g x` for `g ∈ H`, `0` otherwise. -/
def unitFun (x : X) (g : G) : X := if hg : g ∈ H then σ ⟨g, hg⟩ x else 0

end Def

section Counit

variable {M : Type*} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ G M)

/-- Right cosets `H\G`. -/
abbrev RC := Quotient (QuotientGroup.rightRel H)

theorem exists_out_eq (g : G) :
    ∃ h : H, ((Quotient.mk (QuotientGroup.rightRel H) g).out : G) = h * g := by
  have h1 : g * ((Quotient.mk (QuotientGroup.rightRel H) g).out)⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel H) g)
  refine ⟨⟨(g * ((Quotient.mk (QuotientGroup.rightRel H) g).out)⁻¹)⁻¹, H.inv_mem h1⟩, ?_⟩
  show _ = (g * ((Quotient.mk (QuotientGroup.rightRel H) g).out)⁻¹)⁻¹ * g
  group

end Counit

section Disc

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

/-- The (inhomogeneous) 1-cocycle condition. -/
def IsCocycle (c : G → M) : Prop := ∀ g h : G, c (g * h) = c g + ρ g (c h)

variable {ρ}

variable (ρ) (c : G → M)

/-- `(m, a) ↦ (ρ g m + a • c g, a)`. -/
def extRepFun (g : G) : (M × Λ) →ₗ[Λ] (M × Λ) :=
  LinearMap.prod (ρ g ∘ₗ LinearMap.fst Λ M Λ + LinearMap.smulRight (LinearMap.snd Λ M Λ) (c g))
    (LinearMap.snd Λ M Λ)

end RepExt

section FromExt

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  {ρ : Representation Λ G M} {E : Type*} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ G E}
  {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}

/-- The data of an extension `0 → M → E → Λ → 0` of representations (`Λ` with the trivial action). -/
structure IsRepExt (ρ : Representation Λ G M) (ρE : Representation Λ G E) (i : M →ₗ[Λ] E) (p : E →ₗ[Λ] Λ) :
    Prop where
  inj : Function.Injective i
  exact : LinearMap.range i = LinearMap.ker p
  equiv_i : ∀ g : G, i ∘ₗ ρ g = ρE g ∘ₗ i
  equiv_p : ∀ g : G, p ∘ₗ ρE g = p

end FromExt

end RamanujanPetersson.EtCompact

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

theorem mk₀_injective (X Y : C) : Function.Injective (Ext.mk₀ : (X ⟶ Y) → Ext.{w} X Y 0) :=
  (Ext.mk₀_bijective X Y).1

section Pullback

variable [EnoughInjectives C] {X₁ X₃ : C}

/-- The injective presentation `0 → X₁ → I → I/X₁ → 0`. -/
abbrev injPres (X₁ : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι X₁) (cokernel.π (Injective.ι X₁)) (cokernel.condition _)

end Pullback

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

variable (ρ) in
/-- The stabiliser of `v`, as a subgroup. -/
def repStab (v : M) : Subgroup G where
  carrier := {σ | ρ σ v = v}
  mul_mem' {a b} ha hb := by
    show ρ (a * b) v = v
    rw [map_mul, Module.End.mul_apply, show ρ b v = v from hb, show ρ a v = v from ha]
  one_mem' := by
    show ρ 1 v = v
    rw [map_one, Module.End.one_apply]
  inv_mem' {a} ha := by
    show ρ a⁻¹ v = v
    have ha' : ρ a v = v := ha
    conv_lhs => rw [← ha']
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end Rep

section Point

universe u

end Point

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

/-- `Qt N = I/N` for the chosen injective presentation. -/
abbrev Qt (N : D) : D := cokernel (Injective.ι N)

include adj in
theorem pzm : R.PreservesZeroMorphisms := by
  have := adj.isRightAdjoint
  infer_instance

include adj in
theorem plim : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits

variable [R.PreservesZeroMorphisms]

variable [L.PreservesMonomorphisms]

include adj in
theorem injective_push (I : D) [Injective I] : Injective (R.obj I) := adj.map_injective I inferInstance

end LerayG

open RamanujanPetersson.EtSheaves

universe u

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

/-- A closed set of closed points in a noetherian quasi-sober space is finite. -/
theorem finite_of_isClosed_pts {Z : Type*} [TopologicalSpace Z] [NoetherianSpace Z] [QuasiSober Z] {S : Set Z}
    (hS : IsClosed S) (hpts : ∀ z ∈ S, IsClosed ({z} : Set Z)) : S.Finite := by
  obtain ⟨S', hfin, hcl, hirr, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  refine Set.Finite.sUnion hfin fun t ht => ?_
  have hg := (hirr t ht).isGenericPoint_genericPoint_closure
  rw [(hcl t ht).closure_eq] at hg
  have hgs : (hirr t ht).genericPoint ∈ ⋃₀ S' := ⟨t, ht, hg.mem⟩
  rw [← hg.def, (hpts _ hgs).closure_eq]
  exact Set.finite_singleton _

end Top

section Supp

end Supp

end RamanujanPetersson.EtCompact.Cech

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

/-- Level change for Kummer characters: if `β ^ (N / d) = α` then `kchar_d α = kchar_N β mod d`. -/
theorem kchar_level {N d : ℕ} [NeZero N] [NeZero d] {ζ : E} (hζ : IsPrimitiveRoot ζ N)
    (hζd : IsPrimitiveRoot (ζ ^ (N / d)) d) {α β : Eˣ} (hα : α ∈ rad Γ d) (hβ : β ∈ rad Γ N)
    (hβα : β ^ (N / d) = α) (σ : Γ) :
    kchar hζd α σ = (((kchar hζ β σ).val : ℕ) : ZMod d) := by
  rw [kchar_eq_iff hζd hα, ← hβα, Units.val_pow_eq_pow_val, map_pow, kchar_spec hζ hβ σ, mul_pow]
  congr 1
  unfold epow
  rw [ZMod.val_natCast, pow_mod_N hζd, ← pow_mul, ← pow_mul, mul_comm]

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

variable {Ω : Type} [Field Ω] {d : ℕ} [NeZero d] {ζ : Ω} (hζ : IsPrimitiveRoot ζ d)

theorem dlog_mul_of {x y : Ω} (hx : x ^ d = 1) (hy : y ^ d = 1) :
    dlog hζ (x * y) = dlog hζ x + dlog hζ y := by
  conv_lhs => rw [← epow_dlog hζ hx, ← epow_dlog hζ hy, ← epow_add hζ]
  exact dlog_epow hζ _

end Dlog

section Twist

end Twist

section Sum

end Sum

end RamanujanPetersson.EtCompact.KumForm

end

end


