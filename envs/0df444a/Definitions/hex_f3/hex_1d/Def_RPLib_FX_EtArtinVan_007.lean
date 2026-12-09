-- Prove2me | Definitions.hex_f3.hex_1d.Def_RPLib_FX_EtArtinVan_007
-- name    : RPLib_FX_EtArtinVan_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:40:32.576625+00:00
-- url     : https://prove2.me/theorems/f31dfed5-7e69-5efc-8c6e-793241f17c35
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 007
-- statement:
--   File 007 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Stalk`: S4-EtSheaves, part 1: etale sheaves of `Λ`-modules, geometric points and stalks
--   * `S4.Def_RP_EtSheaves_Pull`: S4-EtSheaves, part 2: base change of the small etale site and pullback of etale sheaves
--   * `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
--   * `S4.Def_RP_EtSheaves_PullComp`: S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves
--   * `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
--   * `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
--   * `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
--   * `S4.Def_RP_EtSheaves_StalkRes`: S4-EtSheaves, part 38: stalks of a restriction, on germs
--   * `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
--   * `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
--   * `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
--   * `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
--   * `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
--   * `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
--   * `S4.Def_RP_EtCompact_Obs`: S4-EtCompact, part 50: the Galois obstruction of a lift (F5 of plan v5)
--   * `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
--   * `S4.Def_RP_EtCompact_StdSub`: S4-EtCompact, B1a: standard étale subalgebras of a separable closure
--   * `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
--   * `S4.Def_RP_EtSheaves_ConstFix`: S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially
--   * `S4.Def_RP_EtSheaves_LocalEx`: S4-EtSheaves, O10f part c1: local existence of sections with prescribed generic germs
--   * `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtSheaves_Plumb`: S4-EtSheaves, O10c part 4: from `IsLisse` to a standard etale chart
--   * `S4.Def_RP_EtSheaves_UnramMain`: S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified
--   * `S4.Def_RP_EtCompact_Twist`: S4-EtCompact, part 45: every Galois character is an obstruction (P2 of curve core v4)
--   * `S4.Def_RP_EtCompact_Cop`: S4-EtCompact: finite coproducts of affine etale objects (O8c (B), file C4)
--   * `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
--   * `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
--   * `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
--   * `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
--   * `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
--   * `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
--   * `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
--   * `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
--   * `S4.Def_RP_EtCompact_Delta`: S4-EtCompact: sections with prescribed germs over a closed point (O8c (B), file C6c2)
--   * `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
--   * `S4.Def_RP_EtPBC_A_O2MVo`: S4-EtPBC-A, O2 (MV route), MVo: Mayer-Vietoris for an open `U ⊆ P` and `W : P.Etale`
--   * `S4.Def_RP_EtPBC_A_O2Fl`: S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero
--   * `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_ab.hex_95.Def_RPLib_FX_EtArtinVan_005
import Definitions.hex_a7.hex_c8.Def_RPLib_FX_EtArtinVan_006

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 007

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
* `S4.Def_RP_EtSheaves_PullComp`: S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves
* `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
* `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
* `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
* `S4.Def_RP_EtSheaves_StalkRes`: S4-EtSheaves, part 38: stalks of a restriction, on germs
* `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
* `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
* `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
* `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
* `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
* `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
* `S4.Def_RP_EtCompact_Obs`: S4-EtCompact, part 50: the Galois obstruction of a lift (F5 of plan v5)
* `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
* `S4.Def_RP_EtCompact_StdSub`: S4-EtCompact, B1a: standard étale subalgebras of a separable closure
* `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
* `S4.Def_RP_EtSheaves_ConstFix`: S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially
* `S4.Def_RP_EtSheaves_LocalEx`: S4-EtSheaves, O10f part c1: local existence of sections with prescribed generic germs
* `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtSheaves_Plumb`: S4-EtSheaves, O10c part 4: from `IsLisse` to a standard etale chart
* `S4.Def_RP_EtSheaves_UnramMain`: S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified
* `S4.Def_RP_EtCompact_Twist`: S4-EtCompact, part 45: every Galois character is an obstruction (P2 of curve core v4)
* `S4.Def_RP_EtCompact_Cop`: S4-EtCompact: finite coproducts of affine etale objects (O8c (B), file C4)
* `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
* `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
* `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
* `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
* `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
* `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
* `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
* `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
* `S4.Def_RP_EtCompact_Delta`: S4-EtCompact: sections with prescribed germs over a closed point (O8c (B), file C6c2)
* `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
* `S4.Def_RP_EtPBC_A_O2MVo`: S4-EtPBC-A, O2 (MV route), MVo: Mayer-Vietoris for an open `U ⊆ P` and `W : P.Etale`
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

/-- A sheaf is zero iff all its stalks are zero. -/
theorem isZero_iff_stalk (F : EtSh Λ X) :
    IsZero F ↔ ∀ x : X, IsZero (stalk Λ F x) := by
  constructor
  · intro hF x; exact Functor.map_isZero _ hF
  · intro h
    rw [IsZero.iff_id_eq_zero]
    refine hom_ext_stalk Λ (fun x => ?_)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact (h x).eq_of_src _ _

/-- A short complex of etale sheaves is exact iff it is exact on all stalks. -/
theorem exact_iff_stalk (S : ShortComplex (EtSh Λ X)) :
    S.Exact ↔ ∀ x : X, (S.map ((geomPtAt x).stalkF Λ)).Exact := by
  constructor
  · intro hS x; exact hS.map _
  · intro h
    rw [S.exact_iff_isZero_homology, isZero_iff_stalk]
    intro x
    exact ((ShortComplex.exact_iff_isZero_homology _).1 (h x)).of_iso (S.mapHomologyIso _).symm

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

instance : (etPull f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology := by
  rw [Functor.isContinuous_iff_coverPreserving]
  exact etPull_coverPreserving f

section Sheaves

variable (Λ : Type u) [CommRing Λ]

instance : (affPull f).IsContinuous (Scheme.AffineEtale.topology Y) X.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ Y.smallEtaleTopology _

/-- Pushforward `f_*` of etale sheaves of `Λ`-modules. -/
abbrev push : EtSh Λ X ⥤ EtSh Λ Y :=
  (etPull f).sheafPushforwardContinuous (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology

instance : (push f Λ).IsRightAdjoint := by
  have h1 : ((affPull f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      (Scheme.AffineEtale.topology Y) X.smallEtaleTopology).IsRightAdjoint := inferInstance
  have h2 : (push f Λ ⋙ (Scheme.AffineEtale.Spec Y).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology).IsRightAdjoint := h1
  exact (Functor.isRightAdjoint_comp_iff_left _ _).1 h2

/-- Pullback `f^*` of etale sheaves of `Λ`-modules: the left adjoint of `f_*`. -/
abbrev pull : EtSh Λ Y ⥤ EtSh Λ X :=
  (etPull f).sheafPullback (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology

/-- `f^* ⊣ f_*`. -/
def pullAdj : pull f Λ ⊣ push f Λ := Functor.sheafAdjunctionContinuous _ _ _ _

end Sheaves

section Stalks

/-- The point of `Y`'s site obtained from `s` through `etPull f`. -/
abbrev comapPt (s : GeomPt X) : (Y.smallEtaleTopology).Point :=
  s.point.comap (etPull f) (etPull_coverPreserving f)

/-- The two points of `Y`'s site at `s ≫ f` agree. -/
def comapPtIso (s : GeomPt X) : (s.map f).point ≅ comapPt f s where
  hom := ⟨(fiberMapIso f s).inv⟩
  inv := ⟨(fiberMapIso f s).hom⟩
  hom_inv_id := by ext : 1; exact (fiberMapIso f s).hom_inv_id
  inv_hom_id := by ext : 1; exact (fiberMapIso f s).inv_hom_id

variable (Λ : Type u) [CommRing Λ]

/-- **Stalks of a pullback**: `(f^*F)_s ≅ F_(s ≫ f)`, naturally in `F`. -/
def pullStalkIso (s : GeomPt X) : pull f Λ ⋙ s.stalkF Λ ≅ (s.map f).stalkF Λ :=
  (s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f) (ModuleCat.{u} Λ)).symm ≪≫
    ptIsoSheafFiber Λ (comapPtIso f s)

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

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **`f^*` of a constant sheaf is constant**, naturally in the value: both `constantSheaf ⋙ f^*`
and `constantSheaf` are left adjoint to global sections over `X = X ×_Y Y`. -/
def pullConstIso :
    constantSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ) ⋙ pull f Λ ≅
      constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ) :=
  ((constantSheafAdj _ _ (terminalIsTerminal (C := Y.Etale))).comp (pullAdj f Λ)).leftAdjointUniq
    ((constantSheafAdj _ _ ((terminalIsTerminal (C := Y.Etale)).isTerminalObj (etPull f))).ofNatIsoRight
      (Iso.refl _))

/-- `f^* M_Y ≅ M_X`. -/
def pullConst (M : ModuleCat.{u} Λ) : (pull f Λ).obj (constSh Λ Y M) ≅ constSh Λ X M :=
  (pullConstIso Λ f).app M

end PullConst

variable {X : Scheme.{u}}

/-- `F` is locally constant: every point lies in the image of an etale `U → X` with `F|_U` constant. -/
def IsLocConst (F : EtSh Λ X) : Prop :=
  ∀ x : X, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧
    ∃ M : ModuleCat.{u} Λ, Nonempty ((pull U.hom Λ).obj F ≅ constSh Λ U.left M)

/-- `F` is lisse (locally constant constructible): locally constant with finite values. -/
def IsLisse (F : EtSh Λ X) : Prop :=
  ∀ x : X, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧
    ∃ M : ModuleCat.{u} Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj F ≅ constSh Λ U.left M)

variable {Λ}

theorem IsLisse.isLocConst {F : EtSh Λ X} (hF : IsLisse Λ F) : IsLocConst Λ F := fun x => by
  obtain ⟨U, v, hv, M, -, e⟩ := hF x
  exact ⟨U, v, hv, M, e⟩

/-- A constant sheaf with finite value is lisse. -/
theorem isLisse_constSh (M : ModuleCat.{u} Λ) [Module.Finite Λ M] : IsLisse Λ (constSh Λ X M) :=
  fun x => ⟨etId X, x, rfl, M, inferInstance, ⟨pullConst Λ (𝟙 X) M⟩⟩

/-- If `F|_U ≅ M_U` and `U → X` hits the centre of `s`, then `F_s ≅ M`. -/
theorem nonempty_stalk_iso {F : EtSh Λ X} (U : X.Etale) (v : U.left) (M : ModuleCat.{u} Λ)
    (e : (pull U.hom Λ).obj F ≅ constSh Λ U.left M) (s : GeomPt X) (hv : U.hom v = s.center) :
    Nonempty ((s.stalkF Λ).obj F ≅ M) := by
  have : Etale U.hom := U.prop
  obtain ⟨Ω, pt⟩ := s
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom pt v hv
  let t : GeomPt U.left := ⟨Ω, l⟩
  have ht : t.map U.hom = ⟨Ω, pt⟩ := by rw [← hl]; rfl
  rw [← ht]
  exact ⟨((pullStalkIso U.hom Λ t).app F).symm ≪≫ (t.stalkF Λ).mapIso e ≪≫ constStalkIso Λ t M⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_PullComp =====
section

/-!
# S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves

`pullCompIso g f : (g ≫ f)^* ≅ f^* ⋙ g^*` (from base change along a composite and uniqueness of left
adjoints), `pullCongr` (equal maps give isomorphic pullbacks). Consequently `f^*` preserves locally
constant and lisse sheaves (`IsLocConst.pull`, `IsLisse.pull`): if `F|_U` is constant then
`(f^*F)|_(U ×_Y X)` is constant.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section Comp

variable {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y)

/-- `f_*` along a composite: `g_* ⋙ f_* ≅ (g ≫ f)_*`. -/
def pushCompIso : push g Λ ⋙ push f Λ ≅ push (g ≫ f) Λ :=
  Functor.sheafPushforwardContinuousComp' (etPullCompIso g f).symm (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology W.smallEtaleTopology

/-- **Pullback along a composite**: `(g ≫ f)^* ≅ f^* ⋙ g^*`. -/
def pullCompIso : pull (g ≫ f) Λ ≅ pull f Λ ⋙ pull g Λ :=
  (pullAdj (g ≫ f) Λ).leftAdjointUniq
    (((pullAdj f Λ).comp (pullAdj g Λ)).ofNatIsoRight (pushCompIso Λ g f))

end Comp

/-- Equal morphisms have isomorphic pullback functors. -/
def pullCongr {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') : pull f Λ ≅ pull f' Λ :=
  eqToIso (by rw [h])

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

variable (Λ : Type u) [CommRing Λ]

/-- `res g ⊣ g_*`. -/
def resAdj : res g Λ ⊣ push g Λ :=
  (etCompAdj g).sheafPushforwardContinuous (E := ModuleCat.{u} Λ) U.smallEtaleTopology
    X.smallEtaleTopology

/-- **For etale `g`, `g^*` is restriction**: `g^* ≅ res g`. -/
def pullIsoRes : pull g Λ ≅ res g Λ := (pullAdj g Λ).leftAdjointUniq (resAdj g Λ)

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

variable [FaithfulSMul A B]

theorem algebraMap_trL (b : B) : algebraMap A B (trL A G b) = ∑ σ : G, σ • b := algebraMap_trA A G b

variable {A G} {n : ℕ} {x y : Fin n → B}

/-- The dual basis formula `b = ∑_j tr(y_j b) x_j`. -/
theorem sum_trL_smul (h : CHR G x y) (b : B) : ∑ j, trL A G (y j * b) • x j = b := by
  simp_rw [Algebra.smul_def, algebraMap_trL, smul_mul']
  exact sum_chr h (fun σ => σ • b) |>.trans (one_smul G b)

/-- CHR (3): `B` is a projective `A`-module. -/
theorem projective (h : CHR G x y) : Module.Projective A B := by
  refine Module.Projective.of_split (M := Fin n → A)
    (LinearMap.pi fun j => (trL A G).comp (LinearMap.mulLeft A (y j))) (Fintype.linearCombination A x) ?_
  refine LinearMap.ext fun b => ?_
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.pi_apply,
    LinearMap.mulLeft_apply, LinearMap.id_apply]
  exact sum_trL_smul h b

end Trace

section Torsor

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

variable {A G} [Fintype G] {n : ℕ} {x y : Fin n → B}

variable [IsGaloisGroup G A B] [FaithfulSMul A B]

theorem psi_phi (h : CHR G x y) (u : B ⊗[A] B) : psi x y (phi A G u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [psi, map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, TensorProduct.zero_tmul]
  | tmul b b' =>
    unfold psi
    conv_rhs => rw [← sum_trL_smul (A := A) h b', TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← TensorProduct.smul_tmul, Algebra.smul_def (trL A G (y j * b')), algebraMap_trL, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [phi_tmul, smul_mul']
    ring
  | add u v hu hv => rw [map_add, psi_add, hu, hv]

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

/-- **Separatedness** along a covering sieve. -/
theorem sep_eq (F : EtSh Λ Z) {U : Z.Etale} (R : Sieve U) (hR : R ∈ Z.smallEtaleTopology U)
    (s t : F.obj.obj (op U))
    (h : ∀ ⦃V : Z.Etale⦄ (f : V ⟶ U), R f → (F.obj.map f.op).hom s = (F.obj.map f.op).hom t) : s = t := by
  obtain ⟨u, -, hu⟩ := existsUnique_glueS F R hR (fun V f _ => (F.obj.map f.op).hom t) (by
    intro V₁ V₂ W f₁ f₂ _ _ g₁ g₂ e
    rw [map_map_apply, map_map_apply, e])
  exact (hu s h).trans (hu t fun _ _ _ => rfl).symm

end EqSh

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end TorSec

end RamanujanPetersson.EtSheaves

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

variable (Λ : Type u) [CommRing Λ]

/-- **The germ map** `(res g F)_t ⟶ F_(t ≫ g)`. -/
def resFib (F : EtSh Λ X) : (t.stalkF Λ).obj ((res g Λ).obj F) ⟶ ((t.map g).stalkF Λ).obj F :=
  t.point.presheafFiberDesc (P := ((res g Λ).obj F).obj)
    (fun W b => (t.map g).point.toPresheafFiber ((etComp g).obj W) (liftX g t b) F.obj)
    (fun _ W' f b => ((t.map g).point.toPresheafFiber_w ((etComp g).map f) (liftX g t b) F.obj).trans
      (congrArg (fun a => (t.map g).point.toPresheafFiber ((etComp g).obj W') a F.obj)
        (liftX_map g t f b).symm))

@[reassoc]
theorem germ_resFib (F : EtSh Λ X) (W : U.Etale) (b : t.point.fiber.obj W) :
    t.point.toPresheafFiber W b ((res g Λ).obj F).obj ≫ resFib g t Λ F =
      (t.map g).point.toPresheafFiber ((etComp g).obj W) (liftX g t b) F.obj :=
  GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

theorem resFib_germ (F : EtSh Λ X) (W : U.Etale) (b : t.point.fiber.obj W)
    (z : F.obj.obj (op ((etComp g).obj W))) :
    (resFib g t Λ F).hom (t.point.toPresheafFiber W b ((res g Λ).obj F).obj z) =
      (t.map g).point.toPresheafFiber ((etComp g).obj W) (liftX g t b) F.obj z :=
  congrArg (fun φ => φ.hom z) (germ_resFib g t Λ F W b)

theorem resFib_surjective (F : EtSh Λ X) : Function.Surjective (resFib g t Λ F).hom := by
  intro p
  obtain ⟨W, a, z, rfl⟩ := GrothendieckTopology.Point.toPresheafFiber_jointly_surjective
    (A := ModuleCat.{u} Λ) (t.map g).point (P := F.obj) p
  let a' : CategoryTheory.Over.mk (t.pt ≫ g) ⟶ (Scheme.Etale.forget X).obj W := a
  let T : U.Etale := (etPull g).obj W
  let bl : Spec (CommRingCat.of t.Ω) ⟶ pullback W.hom g := pullback.lift a'.left t.pt (Over.w a')
  let b : t.point.fiber.obj T :=
    (Over.homMk bl (pullback.lift_snd _ _ _) :
      CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget U).obj T)
  let fX : (etComp g).obj T ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom g) pullback.condition trivial
  have hb : (t.map g).point.fiber.map fX (liftX g t b) = a := by
    change (_ : CategoryTheory.Over.mk (t.pt ≫ g) ⟶ (Scheme.Etale.forget X).obj W) = a'
    exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  refine ⟨t.point.toPresheafFiber T b ((res g Λ).obj F).obj ((F.obj.map fX.op).hom z), ?_⟩
  rw [resFib_germ]
  exact (congrArg (fun φ => φ.hom z) ((t.map g).point.toPresheafFiber_w fX (liftX g t b) F.obj)).trans
    (congrArg (fun a => (t.map g).point.toPresheafFiber W a F.obj z) hb)

theorem resFib_injective (F : EtSh Λ X) : Function.Injective (resFib g t Λ F).hom := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨T, b, z, rfl⟩ := GrothendieckTopology.Point.toPresheafFiber_jointly_surjective
    (A := ModuleCat.{u} Λ) t.point (P := ((res g Λ).obj F).obj) q
  rw [resFib_germ] at hq
  have h0 : (t.map g).point.toPresheafFiber ((etComp g).obj T) (liftX g t b) F.obj z =
      (t.map g).point.toPresheafFiber ((etComp g).obj T) (liftX g t b) F.obj 0 := by
    rw [hq]; exact (map_zero _).symm
  obtain ⟨W, f, y, hy, hz⟩ :=
    ((t.map g).point.toPresheafFiber_eq_iff' ((etComp g).obj T) (liftX g t b) z 0).1 h0
  let b' : CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget U).obj T := b
  let y' : CategoryTheory.Over.mk (t.pt ≫ g) ⟶ (Scheme.Etale.forget X).obj W := y
  have hyl : y'.left ≫ f.left = b'.left := congrArg (fun φ : CategoryTheory.Over.mk (t.pt ≫ g) ⟶
    (Scheme.Etale.forget X).obj ((etComp g).obj T) => φ.left) hy
  let W' : U.Etale := etLift g (W := T) W f.left (MorphismProperty.Over.w f)
  let f' : W' ⟶ T := MorphismProperty.Over.homMk f.left rfl trivial
  let yU : t.point.fiber.obj W' :=
    (Over.homMk y'.left (by
        change y'.left ≫ f.left ≫ T.hom = t.pt
        rw [← Category.assoc, hyl]
        exact Over.w b') :
      CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget U).obj W')
  have hyU : t.point.fiber.map f' yU = b := by
    change (_ : CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget U).obj T) = b'
    exact Over.OverMorphism.ext hyl
  let e : (etComp g).obj W' ≅ W := MorphismProperty.Over.isoMk (Iso.refl _)
    (by
    change 𝟙 _ ≫ W.hom = (f.left ≫ T.hom) ≫ g
    rw [Category.id_comp, Category.assoc]
    exact (MorphismProperty.Over.w f).symm)
  have hf : f = e.inv ≫ (etComp g).map f' :=
    MorphismProperty.Over.Hom.ext (Category.id_comp f.left).symm
  have hz0 : (F.obj.map ((etComp g).map f').op).hom z = 0 := by
    have h1 : (F.obj.map e.inv.op).hom ((F.obj.map ((etComp g).map f').op).hom z) = 0 := by
      have h2 : (F.obj.map f.op).hom z = 0 := hz.trans (map_zero _)
      rw [hf, op_comp, CategoryTheory.Functor.map_comp] at h2
      exact h2
    have h3 := congrArg (F.obj.map e.hom.op).hom h1
    rw [map_zero] at h3
    refine Eq.trans ?_ h3
    change _ = (F.obj.map e.inv.op ≫ F.obj.map e.hom.op).hom _
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, e.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [← hyU]
  have hw := congrArg (fun φ => φ.hom z) (t.point.toPresheafFiber_w f' yU ((res g Λ).obj F).obj)
  refine hw.symm.trans ?_
  change (t.point.toPresheafFiber W' yU ((res g Λ).obj F).obj).hom
    ((F.obj.map ((etComp g).map f').op).hom z) = 0
  exact (congrArg (t.point.toPresheafFiber W' yU ((res g Λ).obj F).obj).hom hz0).trans (map_zero _)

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

/-- **Germs of a section of a constant sheaf are locally constant**: near the centre of `t`, the germ of `c` at every
geometric point is the constant germ of one `n ∈ N`. -/
theorem germ_constSh {Y : Scheme.{u}} (N : ModuleCat.{u} Λ) (c : (constSh Λ Y N).obj.obj (op (etId Y)))
    (t : GeomPt Y) :
    ∃ O : Set Y, IsOpen O ∧ t.center ∈ O ∧ ∃ n : N, ∀ t' : GeomPt Y, t'.center ∈ O →
      (t'.point.toPresheafFiber (etId Y) t'.top (constSh Λ Y N).obj).hom c =
        (constStalkIso Λ t' N).inv.hom n := by
  obtain ⟨W, g, ⟨n, hn⟩, b, -⟩ := t.point.jointly_surjective _
    (Presheaf.imageSieve_mem Y.smallEtaleTopology (toSheafify Y.smallEtaleTopology (constPre N)) c) t.top
  have hn' : ((constSh Λ Y N).obj.map g.op).hom c = (constUnit N W).hom n := hn.symm
  refine ⟨Set.range W.hom, W.hom.isOpenMap.isOpen_range, t.center_mem_range b, n, ?_⟩
  rintro t' ⟨w, hw⟩
  obtain ⟨b'⟩ := t'.exists_fiber W w hw
  rw [← t'.eq_top (t'.point.fiber.map g b'), ← GrothendieckTopology.Point.toPresheafFiber_w,
    ModuleCat.hom_comp, LinearMap.comp_apply, hn', ← constUnit_germ t' N W b']
  rfl

/-- The stalk at `t` of `φ : M_Y ⟶ N_Y` on the constant germ of `m` is the germ of `φ(m)`. -/
theorem constMap_germ {Y : Scheme.{u}} {M N : ModuleCat.{u} Λ} (φ : constSh Λ Y M ⟶ constSh Λ Y N)
    (t : GeomPt Y) (m : M) :
    ((t.stalkF Λ).map φ).hom ((constStalkIso Λ t M).inv.hom m) =
      (t.point.toPresheafFiber (etId Y) t.top (constSh Λ Y N).obj).hom
        ((φ.hom.app (op (etId Y))).hom ((constUnit M (etId Y)).hom m)) := by
  rw [← constUnit_germ t M (etId Y) t.top]
  change (constUnit M (etId Y) ≫ t.point.toPresheafFiber (etId Y) t.top (constSh Λ Y M).obj ≫
    t.point.presheafFiber.map φ.hom).hom m = _
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

variable {X : Scheme.{u}}

/-- Stalks of `φ, ψ` at `t ≫ h` agree iff the stalks of `h^*φ, h^*ψ` at `t` agree. -/
theorem stalk_eq_iff_pull {Y : Scheme.{u}} (h : Y ⟶ X) (t : GeomPt Y) {F G : EtSh Λ X} (φ ψ : F ⟶ G) :
    ((t.map h).stalkF Λ).map φ = ((t.map h).stalkF Λ).map ψ ↔
      (t.stalkF Λ).map ((pull h Λ).map φ) = (t.stalkF Λ).map ((pull h Λ).map ψ) := by
  rw [← NatIso.naturality_1 (pullStalkIso h Λ t) φ, ← NatIso.naturality_1 (pullStalkIso h Λ t) ψ,
    Functor.comp_map, Functor.comp_map]
  refine ⟨fun e => (Iso.cancel_iso_hom_right _ _ ((pullStalkIso h Λ t).app G)).1 ?_, fun e => by rw [e]⟩
  simpa using e

end RamanujanPetersson.EtSheaves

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

attribute [local instance] embTower

variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]

/-- Restriction `Gal(Ω/κ) → Gal(K_U/K) = π₁(Spec A)` along `emb`. -/
def toPi1 : (Ω ≃ₐ[κ] Ω) →* Pi1 A K :=
  (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) (maxUnram A K)).comp (AlgEquiv.restrictScalarsHom K)

theorem emb_toPi1 (σ : Ω ≃ₐ[κ] Ω) (x : maxUnram A K) :
    emb A K Ω (toPi1 A K Ω κ σ x) = σ (emb A K Ω x) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) (maxUnram A K) x

theorem toPi1_eq_one_iff (σ : Ω ≃ₐ[κ] Ω) :
    toPi1 A K Ω κ σ = 1 ↔ ∀ x : maxUnram A K, σ (emb A K Ω x) = emb A K Ω x := by
  constructor
  · intro h x
    have := emb_toPi1 A K Ω κ σ x
    rw [h] at this
    exact this.symm
  · intro h
    refine AlgEquiv.ext fun x => ?_
    apply (emb A K Ω).toRingHom.injective
    show emb A K Ω (toPi1 A K Ω κ σ x) = emb A K Ω x
    rw [emb_toPi1, h]

end Abstract

section Generic

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- `κ(η)` as a `K`-algebra through `fracIso`. -/
def genAlg : Algebra K (genField A) := (fracIso A K).toRingHom.toAlgebra

attribute [local instance] genAlg

/-- `κ(η)^sep` as a `K`-algebra. -/
def genAlgSep : Algebra K (SeparableClosure (genField A)) :=
  ((algebraMap (genField A) (SeparableClosure (genField A))).comp (algebraMap K (genField A))).toAlgebra

attribute [local instance] genAlgSep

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

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

theorem fracIso_algebraMap (a : A) :
    fracIso A K (algebraMap A K a) =
      (Scheme.Spec.residueFieldIso (CommRingCat.of A) (genPt A)).inv.hom (algebraMap A _ a) := by
  show (Scheme.Spec.residueFieldIso (CommRingCat.of A) (genPt A)).inv.hom
    (IsLocalization.algEquiv (nonZeroDivisors A) K (⊥ : Ideal A).ResidueField (algebraMap A K a)) = _
  rw [AlgEquiv.commutes]
  rfl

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

theorem algebraMap_ratK (g : RatFunc (constField Fq F)) :
    algebraMap (RatFunc (constField Fq F)) F g = RatFunc.liftAlgHom (aeval (RR.xF Fq F))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_xK_injective Fq F)) g :=
  rfl

instance isScalarTower_ratK :
    IsScalarTower (constField Fq F)[X] (RatFunc (constField Fq F)) F :=
  IsScalarTower.of_algebraMap_eq fun p => by
    rw [algebraMap_ratK, ← div_one (algebraMap (constField Fq F)[X] (RatFunc (constField Fq F)) p),
      ← map_one (algebraMap (constField Fq F)[X] (RatFunc (constField Fq F))),
      RatFunc.liftAlgHom_apply_div, map_one, div_one, algebraMap_polyK]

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

attribute [local instance] Ext.subsingleton_of_injective in
theorem extAdjMap_bijective [EnoughInjectives D] [L.PreservesMonomorphisms]
    (A : C) (B : D) (n : ℕ) : Function.Bijective (extAdjMap adj A B n) := by
  have hR : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  induction n generalizing B with
  | zero => exact extAdjMap_zero_bijective adj A B
  | succ n hn =>
    let I : InjectivePresentation B := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have : Injective (S.map R).X₂ := Functor.PreservesInjectiveObjects.injective_obj I.injective
    have : Injective S.X₂ := I.injective
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (extAdjMap adj A S.X₂ n) (extAdjMap adj A S.X₃ n) (extAdjMap adj A S.X₁ (n + 1))
      (by ext x; exact (extAdjMap_comp_mk₀ adj A S.g x).symm)
      (by ext x; exact (extAdjMap_comp_extClass adj A hS x).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (L.obj A) hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A (hS.map_of_exact R) n (n + 1) rfl))
      (hn _).surjective (hn _)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hS x₁ (by subsingleton) rfl)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ (hS.map_of_exact R) y₁ (by subsingleton) rfl)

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

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

instance push_additive' : (push f Λ).Additive where
  map_add {_ _ _ _} := Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl))

instance pull_additive : (pull f Λ).Additive := (pullAdj f Λ).left_adjoint_additive

end Pull

section Closed

end Closed

section Open

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

instance res_isLeftAdjoint : (res j Λ).IsLeftAdjoint := (resAdj j Λ).isLeftAdjoint

instance res_preservesFiniteColimits : PreservesFiniteColimits (res j Λ) := inferInstance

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

/-- The base point of `specObj E`: the inclusion `E ⊆ Ω`. -/
def specPt : (geomPtAt x0).point.fiber.obj (specObj x0 E) :=
  (Over.homMk (Spec.map (CommRingCat.ofHom (E.val : E →+* SeparableClosure (X.residueField x0))))
    (specPt_w x0 E) : CategoryTheory.Over.mk (geomPtAt x0).pt ⟶ (Scheme.Etale.forget X).obj (specObj x0 E))

end RamanujanPetersson.EtSheaves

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

theorem algebraMap_κ0 (r : A) : algebraMap A (κ0 A) r = botIso A (algebraMap A (⊥ : Ideal A).ResidueField r) := rfl

instance isFractionRing_κ0 : IsFractionRing A (κ0 A) :=
  IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors A)
    { botIso A with commutes' := fun _ => rfl }

instance algΩ : Algebra A (SeparableClosure (κ0 A)) :=
  ((algebraMap (κ0 A) (SeparableClosure (κ0 A))).comp (algebraMap A (κ0 A))).toAlgebra

instance towerΩ : IsScalarTower A (κ0 A) (SeparableClosure (κ0 A)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem ofHom_algebraMap_κ0 : CommRingCat.ofHom (algebraMap A (κ0 A)) =
    CommRingCat.ofHom (algebraMap A (⊥ : Ideal A).ResidueField) ≫
      (Scheme.Spec.residueFieldIso (CommRingCat.of A) (GenBr.genPt A)).inv ≫ (ptResidueIso (GenBr.genPt A)).hom := by
  rfl

/-- `Spec (A → κ(x0)) = (Spec κ(x0) → Y) ≫ g`. -/
theorem map_algebraMap : Spec.map (CommRingCat.ofHom (algebraMap A (κ0 A))) =
    (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))).fromSpecResidueField (x0 A) ≫ gen A := by
  refine (congrArg Spec.map (ofHom_algebraMap_κ0 A)).trans <|
    ((Spec.map_comp _ _).trans (congrArg (· ≫ _) (Spec.map_comp _ _))).trans <|
      (Category.assoc _ _ _).trans <| congrArg₂ (· ≫ ·) (map_ptResidueIso_hom _) ?_
  exact Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (R := CommRingCat.of A)
    (x := (⊥ : PrimeSpectrum A))

/-- The ring map of `x̄ ≫ g : Spec Ω → Spec A` is `algebraMap A Ω`. -/
theorem preimage_pt : Spec.preimage ((geomPtAt (x0 A)).pt ≫ gen A) =
    CommRingCat.ofHom (algebraMap A (SeparableClosure (κ0 A))) := by
  apply Spec.map_injective
  rw [Spec.map_preimage]
  have e1 : (geomPtAt (x0 A)).pt = Spec.map (CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))) ≫
      (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))).fromSpecResidueField (x0 A) := rfl
  have e2 : CommRingCat.ofHom (algebraMap A (SeparableClosure (κ0 A))) =
      CommRingCat.ofHom (algebraMap A (κ0 A)) ≫ CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A))) :=
    rfl
  exact (congrArg (· ≫ gen A) e1).trans <| (Category.assoc _ _ _).trans <|
    (congrArg (Spec.map (CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))) ≫ ·)
      (map_algebraMap A).symm).trans <| (Spec.map_comp _ _).symm.trans (congrArg Spec.map e2.symm)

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

include hN

theorem obs_mul {m : MI} {σ τ : G} (hσ : ∃ n, ι n = ρ σ m - m) (hτ : ∃ n, ι n = ρ τ m - m) :
    obs ρ ι m (σ * τ) = obs ρ ι m σ + obs ρ ι m τ :=
  obs_eq_of hι (adm_mul hι hN hσ hτ)

section Top

variable [TopologicalSpace G] [IsTopologicalGroup G] {m : MI} (Γ : Subgroup G)
  (hΓ : ∀ σ ∈ Γ, ∃ n, ι n = ρ σ m - m) {H : Subgroup G} (hHo : IsOpen (H : Set G))
  (hH : ∀ σ ∈ H, ρ σ m = m)
include hΓ hH

theorem obs_mul_of_mem {σ τ : G} (hσ : σ ∈ Γ) (hτ : τ ∈ Γ) (hτH : τ ∈ H) :
    obs ρ ι m (σ * τ) = obs ρ ι m σ := by
  rw [obs_mul hι hN (hΓ σ hσ) (hΓ τ hτ), obs_eq_zero_of_fix hι (hH τ hτH), add_zero]

include hHo in
/-- The obstruction is locally constant on `Γ`. -/
theorem isLocallyConstant_obs : IsLocallyConstant (fun σ : Γ => obs ρ ι m (σ : G)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have ho : IsOpen {τ : Γ | (σ : G)⁻¹ * (τ : G) ∈ H} :=
    hHo.preimage ((continuous_const.mul continuous_subtype_val))
  have hmem : σ ∈ {τ : Γ | (σ : G)⁻¹ * (τ : G) ∈ H} := by
    show (σ : G)⁻¹ * σ ∈ H
    rw [inv_mul_cancel]
    exact H.one_mem
  filter_upwards [ho.mem_nhds hmem] with τ hτ
  have e : (τ : G) = σ * ((σ : G)⁻¹ * τ) := by group
  show obs ρ ι m (τ : G) = obs ρ ι m (σ : G)
  rw [e]
  exact obs_mul_of_mem hι hN Γ hΓ hH σ.2 (Γ.mul_mem (Γ.inv_mem σ.2) τ.2) hτ

include hHo in
/-- The obstruction has finite range on `Γ` when `G` is compact. -/
theorem finite_range_obs [CompactSpace G] : (Set.range (fun σ : Γ => obs ρ ι m (σ : G))).Finite := by
  classical
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  let f : G ⧸ H → MN := fun c =>
    if h : ∃ σ : Γ, (QuotientGroup.mk (σ : G) : G ⧸ H) = c then obs ρ ι m (h.choose : G) else 0
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨QuotientGroup.mk (σ : G), ?_⟩
  have h : ∃ τ : Γ, (QuotientGroup.mk (τ : G) : G ⧸ H) = QuotientGroup.mk (σ : G) := ⟨σ, rfl⟩
  show (if h : ∃ τ : Γ, (QuotientGroup.mk (τ : G) : G ⧸ H) = QuotientGroup.mk (σ : G) then
    obs ρ ι m (h.choose : G) else 0) = obs ρ ι m (σ : G)
  rw [dif_pos h]
  have hc := QuotientGroup.eq.mp h.choose_spec
  have := obs_mul_of_mem hι hN Γ hΓ hH h.choose.2 (Γ.mul_mem (Γ.inv_mem h.choose.2) σ.2) hc
  rw [show (h.choose : G) * ((h.choose : G)⁻¹ * σ) = σ by group] at this
  exact this.symm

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

/-- **The Kummer cover is étale**: `B[T]/(T^N - u)` is étale over `B` for units `N`, `u`. -/
theorem etale_kum {N : ℕ} (hN0 : N ≠ 0) (hN : IsUnit (N : B)) {u : B} (hu : IsUnit u) :
    Algebra.Etale B (AdjoinRoot (kumPoly N u)) :=
  Algebra.Etale.of_equiv (kumEquiv hN0 hN hu)

end Kummer

section LF

end LF

end RamanujanPetersson.EtCompact.KumEt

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

variable [IsIntegrallyClosed A]

variable (K) in
include K in
theorem etale_sub (θ : Ω) (hθ : IsIntegral A θ) (s : A) (h : (pair θ hθ s).HasMap θ) :
    Algebra.Etale A (sub θ hθ s h) := by
  let e : (pair θ hθ s).Ring ≃ₐ[A] sub θ hθ s h := AlgEquiv.ofInjective _ (lift_injective K θ hθ s h)
  haveI := Algebra.IsStandardEtale.of_equiv e
  infer_instance

variable (K) in
/-- **Standard étale subalgebras**: every finite `T ⊆ Ω` lies in an étale `A`-subalgebra of `Ω` in which `⊥` is the
only ideal over `(0) ⊆ A`. -/
theorem exists_sub [Algebra.IsSeparable K Ω] (T : Finset Ω) :
    ∃ S : Subalgebra A Ω, Algebra.Etale A S ∧ (∀ t ∈ T, t ∈ S) ∧
      ∀ P : Ideal S, P.comap (algebraMap A S) = ⊥ → P = ⊥ := by
  classical
  -- a primitive element of `K⟮T⟯`
  let M : IntermediateField K Ω := IntermediateField.adjoin K (T : Set Ω)
  haveI : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsSeparable.isSeparable K x).isIntegral)
  haveI : Algebra.IsSeparable K M := Algebra.isSeparable_tower_bot_of_isSeparable K M Ω
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K M
  have hT0 : ∀ t ∈ T, t ∈ IntermediateField.adjoin K {(α : Ω)} := by
    intro t ht
    have htM : t ∈ M := IntermediateField.subset_adjoin K _ ht
    have : t ∈ (IntermediateField.adjoin K {α}).map M.val :=
      (IntermediateField.mem_map _).2 ⟨⟨t, htM⟩, by rw [hα]; exact IntermediateField.mem_top, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_singleton] at this
  -- an integral multiple
  obtain ⟨d, hd0, hdi⟩ := (isAlgebraic_A (A := A) K (α : Ω)).exists_integral_multiple
  set θ : Ω := d • (α : Ω) with hθdef
  have hd : algebraMap A Ω d ≠ 0 := fun h0 => hd0 (algebraMap_injective K (h0.trans (map_zero _).symm))
  have hle : IntermediateField.adjoin K {(α : Ω)} ≤ IntermediateField.adjoin K {θ} := by
    rw [IntermediateField.adjoin_simple_le_iff]
    have e : (α : Ω) = (algebraMap K Ω (algebraMap A K d))⁻¹ * θ := by
      rw [hθdef, Algebra.smul_def, ← IsScalarTower.algebraMap_apply A K Ω, inv_mul_cancel_left₀ hd]
    rw [e]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _)) (IntermediateField.mem_adjoin_simple_self K θ)
  have hθK : IsIntegral K θ := (Algebra.IsSeparable.isSeparable K θ).isIntegral
  have hT1 : ∀ t ∈ T, ∃ b : A, b ≠ 0 ∧ ∃ Q : A[X], algebraMap A Ω b * t = aeval θ Q := by
    intro t ht
    have h1 : t ∈ (IntermediateField.adjoin K {θ}).toSubalgebra := hle (hT0 t ht)
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθK.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 h1
    exact exists_clear A θ P
  choose! b hb0 Q hQ using hT1
  let s : A := ∏ t ∈ T, b t
  have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.2 hb0
  have hs : algebraMap A Ω s ≠ 0 := fun h0 => hs0 (algebraMap_injective K (h0.trans (map_zero _).symm))
  have hsep : aeval θ (derivative (minpoly A θ)) ≠ 0 := by
    have := Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable K θ)
      (minpoly.aeval K θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' K hdi, derivative_map, aeval_map_algebraMap] at this
  let h := hasMap θ hdi hsep hs
  refine ⟨sub θ hdi s h, etale_sub K θ hdi s h, fun t ht => ?_, eq_bot_of_comap K _⟩
  have hbt : algebraMap A Ω (b t) ≠ 0 := fun h0 => hb0 t ht (algebraMap_injective K (h0.trans (map_zero _).symm))
  have hinv : (algebraMap A Ω (b t))⁻¹ ∈ sub θ hdi s h := by
    have hsplit : algebraMap A Ω s = algebraMap A Ω (b t) * algebraMap A Ω (∏ t' ∈ T.erase t, b t') := by
      rw [← map_mul, Finset.mul_prod_erase T b ht]
    have hp : algebraMap A Ω (∏ t' ∈ T.erase t, b t') ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsplit
      exact hs hsplit
    have e : (algebraMap A Ω (b t))⁻¹ = algebraMap A Ω (∏ t' ∈ T.erase t, b t') * (algebraMap A Ω s)⁻¹ := by
      rw [hsplit, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (inv_mem_sub θ hdi s h hsep hs)
  have e : t = (algebraMap A Ω (b t))⁻¹ * aeval θ (Q t) := by
    rw [← hQ t ht, inv_mul_cancel_left₀ hbt]
  rw [e]
  exact Subalgebra.mul_mem _ hinv (aeval_mem_sub θ hdi s h _)

end RamanujanPetersson.EtCompact.StdSub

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

section Main

variable (x : S) (f : B[X]) (hf : f.Monic) (hfx : aeval x f = 0)
  (hd : IsUnit (aeval x (derivative f)))
  {𝔮 𝔭₁ 𝔭₂ : Ideal S} [𝔮.IsPrime] [𝔭₁.IsPrime] [𝔭₂.IsPrime]
  (h₁ : 𝔭₁ ≤ 𝔮) (h₂ : 𝔭₂ ≤ 𝔮)
  (h₁0 : 𝔭₁.comap (algebraMap B S) = ⊥) (h₂0 : 𝔭₂.comap (algebraMap B S) = ⊥)

include hf hfx hd h₁ h₂ h₁0 h₂0 in
/-- The two minimal polynomials agree: otherwise `f'(x) ∈ 𝔮`. -/
theorem minpoly_eq_of_le :
    minpoly B (Ideal.Quotient.mk 𝔭₁ x) = minpoly B (Ideal.Quotient.mk 𝔭₂ x) := by
  by_contra hne
  have hint1 := isIntegral_mk 𝔭₁ x f hf hfx
  have hint2 := isIntegral_mk 𝔭₂ x f hf hfx
  have hm1 := minpoly.monic hint1
  have hm2 := minpoly.monic hint2
  have hf1 : minpoly B (Ideal.Quotient.mk 𝔭₁ x) ∣ f :=
    (mem_iff_minpoly_dvd 𝔭₁ h₁0 x f hf hfx f).1 (by rw [hfx]; exact 𝔭₁.zero_mem)
  have hf2 : minpoly B (Ideal.Quotient.mk 𝔭₂ x) ∣ f :=
    (mem_iff_minpoly_dvd 𝔭₂ h₂0 x f hf hfx f).1 (by rw [hfx]; exact 𝔭₂.zero_mem)
  have hinjK : Function.Injective (algebraMap B (FractionRing B)) :=
    IsFractionRing.injective B (FractionRing B)
  have irr1 : Irreducible ((minpoly B (Ideal.Quotient.mk 𝔭₁ x)).map
      (algebraMap B (FractionRing B))) :=
    (hm1.irreducible_iff_irreducible_map_fraction_map (K := FractionRing B)).1
      (minpoly.irreducible hint1)
  have irr2 : Irreducible ((minpoly B (Ideal.Quotient.mk 𝔭₂ x)).map
      (algebraMap B (FractionRing B))) :=
    (hm2.irreducible_iff_irreducible_map_fraction_map (K := FractionRing B)).1
      (minpoly.irreducible hint2)
  have ndvd : ¬ (minpoly B (Ideal.Quotient.mk 𝔭₁ x)).map (algebraMap B (FractionRing B)) ∣
      (minpoly B (Ideal.Quotient.mk 𝔭₂ x)).map (algebraMap B (FractionRing B)) := by
    intro h
    exact hne (map_injective _ hinjK
      (eq_of_monic_of_associated (hm1.map _) (hm2.map _) (irr1.associated_of_dvd irr2 h)))
  have cop := (irr1.coprime_iff_not_dvd).2 ndvd
  have hK := cop.mul_dvd (Polynomial.map_dvd (algebraMap B (FractionRing B)) hf1)
    (Polynomial.map_dvd (algebraMap B (FractionRing B)) hf2)
  rw [← Polynomial.map_mul] at hK
  obtain ⟨h, hh⟩ := (map_dvd_map _ hinjK (hm1.mul hm2)).1 hK
  have ha1 : aeval x (minpoly B (Ideal.Quotient.mk 𝔭₁ x)) ∈ 𝔮 :=
    h₁ ((mem_iff_minpoly_dvd 𝔭₁ h₁0 x f hf hfx _).2 dvd_rfl)
  have ha2 : aeval x (minpoly B (Ideal.Quotient.mk 𝔭₂ x)) ∈ 𝔮 :=
    h₂ ((mem_iff_minpoly_dvd 𝔭₂ h₂0 x f hf hfx _).2 dvd_rfl)
  have hmem : aeval x (derivative f) ∈ 𝔮 := by
    rw [hh, derivative_mul, derivative_mul]
    simp only [map_add, map_mul]
    exact 𝔮.add_mem (𝔮.mul_mem_right _ (𝔮.add_mem (𝔮.mul_mem_left _ ha2)
      (𝔮.mul_mem_right _ ha1))) (𝔮.mul_mem_right _ (𝔮.mul_mem_right _ ha1))
  exact Ideal.IsPrime.ne_top ‹𝔮.IsPrime› (Ideal.eq_top_of_isUnit_mem _ hmem hd)

end Main

/-- Equal minimal polynomials give `𝔭₁ ≤ 𝔭₂`, using the generation property. -/
theorem le_of_minpoly_eq (x : S) (f : B[X]) (hf : f.Monic) (hfx : aeval x f = 0)
    (hgen : ∀ s : S, ∃ p : B[X], ∃ u : S, IsUnit u ∧ s * u = aeval x p)
    {𝔭₁ 𝔭₂ : Ideal S} [𝔭₁.IsPrime] [𝔭₂.IsPrime]
    (h₁0 : 𝔭₁.comap (algebraMap B S) = ⊥) (h₂0 : 𝔭₂.comap (algebraMap B S) = ⊥)
    (heq : minpoly B (Ideal.Quotient.mk 𝔭₁ x) = minpoly B (Ideal.Quotient.mk 𝔭₂ x)) :
    𝔭₁ ≤ 𝔭₂ := by
  intro s hs
  obtain ⟨p, u, hu, hsu⟩ := hgen s
  have h1 : aeval x p ∈ 𝔭₁ := hsu ▸ 𝔭₁.mul_mem_right u hs
  have hdv : minpoly B (Ideal.Quotient.mk 𝔭₂ x) ∣ p :=
    heq ▸ (mem_iff_minpoly_dvd 𝔭₁ h₁0 x f hf hfx p).1 h1
  have h2 : s * u ∈ 𝔭₂ := hsu ▸ (mem_iff_minpoly_dvd 𝔭₂ h₂0 x f hf hfx p).2 hdv
  exact (Ideal.mul_unit_mem_iff_mem 𝔭₂ hu).1 h2

end RamanujanPetersson.EtSheaves.Unibranch

end

end

-- ===== S4.Def_RP_EtSheaves_ConstFix =====
section

/-!
# S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially

Let `g : Y ⟶ X` be etale with `g^* F ≅ M_Y` constant, and `t` a geometric point of `Y`. Every element of
`F_(t ≫ g)` is the germ of a section of `F` over `Y → X` at the lift `t` (`exists_germ_of_triv`). Hence an
automorphism `τ` of `Spec Ω` with `τ ≫ t = t` acts trivially on `F_(t ≫ g)` (`stalkAut_triv_eq_id`), and
`σ ∈ Gal(κ(x)^sep/κ(x))` with `Spec σ ≫ l = l` for a lift `l : Spec Ω ⟶ Y` of `x̄` acts trivially on `F_x̄`
(`galRep_eq_id_of_triv`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

/-- The stalk of `φ : M_Y ⟶ G` on the constant germ of `m` is the germ of `φ(m)` over the identity. -/
theorem stalkMap_constGerm {Y : Scheme.{u}} {M : ModuleCat.{u} Λ} {G : EtSh Λ Y} (φ : constSh Λ Y M ⟶ G)
    (t : GeomPt Y) (m : M) :
    ((t.stalkF Λ).map φ).hom ((constStalkIso Λ t M).inv.hom m) =
      (t.point.toPresheafFiber (etId Y) t.top G.obj).hom
        ((φ.hom.app (op (etId Y))).hom ((constUnit M (etId Y)).hom m)) := by
  rw [← constUnit_germ t M (etId Y) t.top]
  change (constUnit M (etId Y) ≫ t.point.toPresheafFiber (etId Y) t.top (constSh Λ Y M).obj ≫
    t.point.presheafFiber.map φ.hom).hom m = _
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

end RamanujanPetersson.EtSheaves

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

/-- The same for the chart `(etComp h).obj (etId T)`, read in `T`. -/
theorem centre_over_chart {T : Scheme.{u}} (h : T ⟶ X) [Etale h]
    (b : (geomPtAt x0).point.fiber.obj ((etComp h).obj (etId T))) :
    h (((geomPtAt x0).liftOf b).left (IsLocalRing.closedPoint (SeparableClosure (X.residueField x0)))) = x0 :=
  centre_over x0 ((etComp h).obj (etId T)) b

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

/-- **Charts** for `G` at `x0`: every point of every etale `U → X` has an etale neighbourhood `T → X` over `U` on
which `G` is constant and which has at most one point over `x0`. -/
def HChart (G : EtSh Λ X) : Prop :=
  ∀ (U : X.Etale) (u : U.left), ∃ (T : Scheme.{u}) (h : T ⟶ X) (_ : Etale h)
    (g : (etComp h).obj (etId T) ⟶ U) (w : ((etComp h).obj (etId T)).left), g.left w = u ∧
    (∃ M : ModuleCat.{u} Λ, Nonempty ((pull h Λ).obj G ≅ constSh Λ T M)) ∧
    ∀ w₁ w₂ : T, h w₁ = x0 → h w₂ = x0 → w₁ = w₂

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

/-- Constant sections over a nonempty object are injective. -/
theorem constUnit_injective {W : Y.Etale} (w : W.left) : Function.Injective (constUnit M W).hom := by
  obtain ⟨b⟩ := (geomPtAt (W.hom w)).exists_fiber W w (center_geomPtAt _).symm
  refine (injective_iff_map_eq_zero (constUnit M W).hom).2 fun n hn => ?_
  have h := congrArg (fun φ => φ.hom n) (constUnit_germ (geomPtAt (W.hom w)) M W b)
  change ((geomPtAt (W.hom w)).point.toPresheafFiber W b (constSh Λ Y M).obj).hom
    ((constUnit M W).hom n) = _ at h
  rw [hn, map_zero] at h
  exact (iso_inv_eq_zero (constStalkIso Λ (geomPtAt (W.hom w)) M) n).1 h.symm

/-- **Sections of a constant sheaf over an object with at most one point are constant.** -/
theorem eq_constUnit {W : Y.Etale} (hW : ∀ a b : W.left, a = b) (c : (constSh Λ Y M).obj.obj (op W)) :
    ∃ n : M, c = (constUnit M W).hom n := by
  have key : ∃ n : M, ∀ w : W.left, ∃ (V : Y.Etale) (f : V ⟶ W) (v : V.left),
      ((constSh Λ Y M).obj.map f.op).hom c = (constUnit M V).hom n ∧ f.left v = w := by
    by_cases h : Nonempty W.left
    · obtain ⟨w0⟩ := h
      obtain ⟨V, f, v, ⟨n, hn⟩, hv⟩ := (mem_smallEtale_iff W _).1
        (Presheaf.imageSieve_mem Y.smallEtaleTopology (toSheafify Y.smallEtaleTopology (constPre M)) c) w0
      exact ⟨n, fun w => ⟨V, f, v, hn.symm, hv.trans (hW w0 w)⟩⟩
    · exact ⟨0, fun w => (h ⟨w⟩).elim⟩
  obtain ⟨n, hn⟩ := key
  let R : Sieve W :=
    { arrows := fun _ f => ((constSh Λ Y M).obj.map f.op).hom c =
        ((constSh Λ Y M).obj.map f.op).hom ((constUnit M W).hom n)
      downward_closed := fun {_ _} {f} hf g => by
        show ((constSh Λ Y M).obj.map (g ≫ f).op).hom c =
          ((constSh Λ Y M).obj.map (g ≫ f).op).hom ((constUnit M W).hom n)
        rw [← map_map_apply, ← map_map_apply, hf] }
  have hR : R ∈ Y.smallEtaleTopology W := (mem_smallEtale_iff W R).2 fun w => by
    obtain ⟨V, f, v, h1, h2⟩ := hn w
    exact ⟨V, f, v, h1.trans (cU_map M f n).symm, h2⟩
  exact ⟨n, sep_eq (constSh Λ Y M) R hR c _ fun _ f hf => hf⟩

/-- The presheaf map `M ⟶ (g_* M_Y)(V)` onto the constant sections. -/
def cPre : constPre (X := X) M ⟶ ((push g Λ).obj (constSh Λ Y M)).obj :=
  Functor.whiskerLeft (etPull g).op (toSheafify Y.smallEtaleTopology (constPre M))

/-- `uC : M_X ⟶ g_* M_Y`, constant sections to constant sections. -/
def uC : constSh Λ X M ⟶ (push g Λ).obj (constSh Λ Y M) :=
  ObjectProperty.homMk (sheafifyLift X.smallEtaleTopology (cPre g M) ((push g Λ).obj (constSh Λ Y M)).property)

theorem uC_constUnit (V : X.Etale) (n : M) :
    ((uC g M).hom.app (op V)).hom ((constUnit M V).hom n) = (constUnit M ((etPull g).obj V)).hom n :=
  congrArg (fun φ => (φ.app (op V)).hom n)
    (toSheafify_sheafifyLift X.smallEtaleTopology (cPre g M) ((push g Λ).obj (constSh Λ Y M)).property)

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

theorem hne_gη (V : (Spec (CommRingCat.of A)).Etale) (v : V.left) : Nonempty ((etPull (gη A)).obj V).left := by
  have : Etale V.hom := V.prop
  obtain ⟨v', hv'⟩ := genPt_mem' A _ V.hom.isOpenMap.isOpen_range ⟨_, v, rfl⟩
  obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := gη A) v'
    (IsLocalRing.closedPoint _) (hv'.trans (Scheme.fromSpecResidueField_apply _ _).symm)
  exact ⟨p⟩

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

/-- `κ(η)^sep` as an `A`-algebra through `κ(η)`. -/
def genAlgA : Algebra A (SeparableClosure (genField A)) :=
  ((algebraMap (genField A) (SeparableClosure (genField A))).comp (toGen A)).toAlgebra

attribute [local instance] genAlgA

theorem genAlgA_apply (a : A) :
    algebraMap A (SeparableClosure (genField A)) a =
      algebraMap (genField A) (SeparableClosure (genField A)) (toGen A a) := rfl

/-- `Spec (A → κ(η)^sep)` is the generic geometric point `η̄`. -/
theorem spec_algebraMap :
    Spec.map (CommRingCat.ofHom (algebraMap A (SeparableClosure (genField A)))) =
      (geomPtAt (genPt A)).pt := by
  change _ = Spec.map (CommRingCat.ofHom (algebraMap (genField A) (SeparableClosure (genField A)))) ≫
    (Spec (CommRingCat.of A)).fromSpecResidueField (genPt A)
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp, ← Spec.map_comp]
  rfl

end RamanujanPetersson.EtSheaves.Plumb

end

end

-- ===== S4.Def_RP_EtSheaves_UnramMain =====
section

/-!
# S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified

For a lisse `F` on `Spec A` (`A` an integrally closed domain with fraction field `K`), the Galois
representation on the generic stalk `F_η̄` is trivial on the kernel of `Gal(κ(η)^sep/κ(η)) → π₁(Spec A)`
(`galRep_unram`). The fixed field `L0` of its (open) kernel is a finite Galois extension of `K`; its copy
in `K̄` is unramified over `A` (`unram`): an inertia element lifts (`InertiaLift.exists_inertia_lift`) to an
automorphism fixing a chart point (`Plumb.exists_chart`), hence `L0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.UnramMain

open GenBr

attribute [local instance] genAlg genAlgSep Plumb.genAlgA

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

theorem fracIso_algebraMap' (a : A) : fracIso A K (algebraMap A K a) = Plumb.toGen A a := by
  show (Scheme.Spec.residueFieldIso (CommRingCat.of A) (genPt A)).inv.hom
    (IsLocalization.algEquiv (nonZeroDivisors A) K (⊥ : Ideal A).ResidueField (algebraMap A K a)) = _
  rw [AlgEquiv.commutes]
  rfl

end RamanujanPetersson.EtSheaves.UnramMain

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

theorem twRep_apply (χ : Gal x0 → M) (hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ) (σ : Gal x0) (v : M × Λ) :
    twRep x0 χ hχ σ v = (v.1 + v.2 • χ σ, v.2) := rfl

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

end Cop

variable {Λ : Type u} [CommRing Λ]

/-- Sections of a sheaf agreeing on a covering family agree. -/
theorem sep_of_cover (F : EtSh Λ Y) {U : Y.Etale} {I : Type*} {V : I → Y.Etale} (f : ∀ i, V i ⟶ U)
    (hR : Sieve.ofArrows V f ∈ Y.smallEtaleTopology U) (s s' : F.obj.obj (op U))
    (h : ∀ i, (F.obj.map (f i).op).hom s = (F.obj.map (f i).op).hom s') : s = s' := by
  obtain ⟨t, -, hu⟩ := existsUnique_glue F f hR (fun i => (F.obj.map (f i).op).hom s)
    (fun i j W gi gj e => by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp,
        ← op_comp, e])
  exact (hu s fun i => rfl).trans (hu s' fun i => (h i).symm).symm

/-- **Gluing along the coproduct injections.** -/
theorem cop_glue {ι : Type u} (S : ι → Y.Etale) (F : EtSh Λ Y) (x : ∀ k, F.obj.obj (op (S k))) :
    ∃ s, ∀ k, (F.obj.map (copι S k).op).hom s = x k := by
  classical
  obtain ⟨s, hs, -⟩ := existsUnique_glue F (copι S) (cop_cover S) x fun i j W gi gj e => by
    have e' : gi.left ≫ Sigma.ι (fun k => (S k).left) i = gj.left ≫ Sigma.ι (fun k => (S k).left) j :=
      congrArg (fun φ : W ⟶ cop S => φ.left) e
    by_cases hij : i = j
    · subst hij
      have : gi = gj := MorphismProperty.Over.Hom.ext ((cancel_mono _).1 e')
      rw [this]
    · have hz := isZero_obj_of_isEmpty Λ F W (isEmpty_of_commSq_sigmaι_of_ne ⟨e'⟩ hij)
      exact (ModuleCat.subsingleton_of_isZero hz).elim _ _
  exact ⟨s, hs⟩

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

section Nerve0

variable {V T : Y.Etale} (f : V ⟶ T)

/-- **Descent** along a surjective arrow: a Cech `0`-cocycle comes from `T`. -/
theorem descend (F : EtSh Λ Y) (hf : Function.Surjective f.left) (x : F.obj.obj (op (nv f 0)))
    (hx : (cd F f 0 1).hom x = 0) :
    ∃ p : F.obj.obj (op T), (F.obj.map (base0 f).op).hom p = x := by
  rw [cech_d0_apply, sub_eq_zero] at hx
  obtain ⟨p, hp, -⟩ := existsUnique_glue F (fun _ : Unit => base0 f) (cover_of_surjective _ (base0_surj f hf))
    (fun _ => x) (fun _ _ Z gi gj e => by
      have w : ∀ j : Fin 2, (![gi ≫ pi0 f, gj ≫ pi0 f] : Fin 2 → (Z ⟶ V)) j ≫ f = gi ≫ base0 f := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · simp [Category.assoc]
        · simp [Category.assoc, e]
      obtain ⟨ℓ, hℓ0, hℓ1⟩ : ∃ ℓ : Z ⟶ nv f 1, ℓ ≫ dl f 0 = gj ∧ ℓ ≫ dl f 1 = gi := by
        refine ⟨WidePullback.lift (gi ≫ base0 f) _ w, ?_, ?_⟩
        · refine WidePullback.hom_ext (fun _ : Fin 1 => f) _ _ (fun j => ?_) ?_
          · rw [Subsingleton.elim j 0, Category.assoc, δ_π0, show (0 : Fin 2).succAbove 0 = 1 from rfl]
            exact WidePullback.lift_π ..
          · rw [Category.assoc, δ_base0]
            exact (WidePullback.lift_base ..).trans e
        · refine WidePullback.hom_ext (fun _ : Fin 1 => f) _ _ (fun j => ?_) ?_
          · rw [Subsingleton.elim j 0, Category.assoc, δ_π0, show (1 : Fin 2).succAbove 0 = 0 from rfl]
            exact WidePullback.lift_π ..
          · rw [Category.assoc, δ_base0]
            exact WidePullback.lift_base ..
      rw [← hℓ0, ← hℓ1, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, ModuleCat.comp_apply,
        ModuleCat.comp_apply, hx])
  exact ⟨p, hp ()⟩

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

section Fib

end Fib

section Germ

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- **A section all of whose germs vanish is zero.** -/
theorem eq_zero_of_germs {T : Y.Etale} (s : F.obj.obj (op T))
    (h : ∀ (x : Y) (a : (geomPtAt x).point.fiber.obj T),
      ((geomPtAt x).point.toPresheafFiber T a F.obj).hom s = 0) : s = 0 := by
  choose V g b hb hs using fun p : Σ x : Y, (geomPtAt x).point.fiber.obj T =>
    exists_nbhd_of_germ_eq_zero F p.1 p.2 s (h p.1 p.2)
  refine sep_of_cover F g ?_ s 0 fun p => (hs p).trans (map_zero _).symm
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 ?_
  obtain ⟨a, ha⟩ := exists_fib_over T t
  refine ⟨⟨_, a⟩, fpt (T.hom t) (b ⟨_, a⟩), ?_⟩
  have e := congrArg (fun c => fpt (T.hom t) c) (hb ⟨_, a⟩)
  exact (fib_left_map _ _ _).symm.trans (e.trans ha)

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

variable (ρ) in
/-- The action of `G` on `orbSub ρ f`. -/
def orbAct (f : G × G → M) : DistribMulAction G (orbSub ρ f) where
  smul σ m := ⟨ρ σ m, orbSub_stable f σ m.2⟩
  one_smul m := Subtype.ext (show ρ 1 (m : M) = m by rw [map_one, Module.End.one_apply])
  mul_smul σ τ m := Subtype.ext (show ρ (σ * τ) (m : M) = ρ σ (ρ τ m) by rw [map_mul, Module.End.mul_apply])
  smul_zero σ := Subtype.ext (show ρ σ (0 : M) = 0 from map_zero _)
  smul_add σ m m' := Subtype.ext (show ρ σ ((m : M) + m') = ρ σ m + ρ σ m' from map_add _ _ _)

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

theorem sub_apply (f : sub H σ) (h : H) (g : G) : (f : G → X) (h * g) = σ h ((f : G → X) g) :=
  (mem_sub H σ).1 f.2 h g

/-- Right translation `(τ f) g = f (g τ)`. -/
def act (τ : G) : sub H σ →ₗ[Λ] sub H σ where
  toFun f := ⟨fun g => (f : G → X) (g * τ), (mem_sub H σ).2 fun h g => by
    show (f : G → X) (h * g * τ) = σ h ((f : G → X) (g * τ))
    rw [mul_assoc]
    exact sub_apply H σ f h (g * τ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The co-induced representation** `CoInd_H^G σ`. -/
def rep : Representation Λ G (sub H σ) where
  toFun := act H σ
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show (f : G → X) (g * 1) = (f : G → X) g
    rw [mul_one])
  map_mul' τ τ' := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show (f : G → X) (g * (τ * τ')) = (f : G → X) (g * τ * τ')
    rw [mul_assoc])

theorem unitFun_mem (x : X) : unitFun H σ x ∈ sub H σ := (mem_sub H σ).2 fun h g => by
  by_cases hg : g ∈ H
  · have hhg : (h : G) * g ∈ H := H.mul_mem h.2 hg
    rw [unitFun, unitFun, dif_pos hhg, dif_pos hg]
    show σ (h * ⟨g, hg⟩) x = σ h (σ ⟨g, hg⟩ x)
    rw [map_mul, Module.End.mul_apply]
  · have hhg : (h : G) * g ∉ H := fun h' => hg (by simpa using H.mul_mem (H.inv_mem h.2) h')
    rw [unitFun, unitFun, dif_neg hhg, dif_neg hg, map_zero]

/-- The `H`-equivariant unit `X → CoInd_H^G X`. -/
def unit : X →ₗ[Λ] sub H σ where
  toFun x := ⟨unitFun H σ x, unitFun_mem H σ x⟩
  map_add' x y := Subtype.ext (funext fun g => by
    show unitFun H σ (x + y) g = unitFun H σ x g + unitFun H σ y g
    unfold unitFun
    split_ifs <;> simp)
  map_smul' c x := Subtype.ext (funext fun g => by
    show unitFun H σ (c • x) g = c • unitFun H σ x g
    unfold unitFun
    split_ifs <;> simp)

variable {Y : Type*} [AddCommGroup Y] [Module Λ Y] {σ} {σY : Representation Λ H Y}

/-- Functoriality of co-induction. -/
def map (φ : X →ₗ[Λ] Y) (hφ : ∀ h : H, φ ∘ₗ σ h = σY h ∘ₗ φ) : sub H σ →ₗ[Λ] sub H σY where
  toFun f := ⟨fun g => φ ((f : G → X) g), (mem_sub H σY).2 fun h g => by
    rw [sub_apply H σ f h g]
    exact LinearMap.congr_fun (hφ h) _⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add φ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul φ _ _)

variable (φ : X →ₗ[Λ] Y) (hφ : ∀ h : H, φ ∘ₗ σ h = σY h ∘ₗ φ)

theorem map_injective (hinj : Function.Injective φ) : Function.Injective (map H φ hφ) := fun _ _ e =>
  Subtype.ext (funext fun g => hinj (congrArg (fun F : sub H σY => (F : G → Y) g) e))

end Def

section Counit

variable {M : Type*} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ G M)

theorem inv_apply_mul (f : sub H (ρ.comp H.subtype)) (h : H) (g : G) :
    ρ (h * g)⁻¹ ((f : G → M) (h * g)) = ρ g⁻¹ ((f : G → M) g) := by
  rw [sub_apply]
  show ρ ((h : G) * g)⁻¹ (ρ (h : G) ((f : G → M) g)) = _
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

theorem term_eq (f : sub H (ρ.comp H.subtype)) (c : RC H) (g : G)
    (hc : Quotient.mk (QuotientGroup.rightRel H) g = c) :
    ρ (c.out)⁻¹ ((f : G → M) c.out) = ρ g⁻¹ ((f : G → M) g) := by
  subst hc
  obtain ⟨h, hh⟩ := exists_out_eq H g
  rw [hh, inv_apply_mul]

variable [Fintype (RC H)]

/-- **The counit** `CoInd_H^G (Res ρ) → M`, `f ↦ ∑_{Hg} g⁻¹ f(g)`. -/
def counit : sub H (ρ.comp H.subtype) →ₗ[Λ] M :=
  ∑ c : RC H, ρ (c.out)⁻¹ ∘ₗ LinearMap.proj (R := Λ) (φ := fun _ : G => M) c.out ∘ₗ
    (sub H (ρ.comp H.subtype)).subtype

theorem counit_apply (f : sub H (ρ.comp H.subtype)) :
    counit H ρ f = ∑ c : RC H, ρ (c.out)⁻¹ ((f : G → M) c.out) := by
  rw [counit, LinearMap.sum_apply]
  rfl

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

variable {ρ}

variable (ρ) (c : G → M)

/-- **The extension of `Λ` (trivial action) by `M` with cocycle `c`.** -/
def extRep (hc : IsCocycle ρ c) : Representation Λ G (M × Λ) where
  toFun := extRepFun ρ c
  map_one' := LinearMap.ext fun v => by
    rw [extRepFun_apply, hc.map_one, map_one, smul_zero, add_zero]
    rfl
  map_mul' g h := LinearMap.ext fun v => by
    show extRepFun ρ c (g * h) v = extRepFun ρ c g (extRepFun ρ c h v)
    rw [extRepFun_apply, extRepFun_apply, extRepFun_apply, hc g h, map_mul]
    show ((ρ g) ((ρ h) v.1) + v.2 • (c g + (ρ g) (c h)), v.2) = ((ρ g) ((ρ h) v.1 + v.2 • c h) + v.2 • c g, v.2)
    rw [map_add, map_smul, smul_add]
    congr 1
    abel

end RepExt

section FromExt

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

section Pullback

variable [EnoughInjectives C] {X₁ X₃ : C}

variable (s : X₃ ⟶ cokernel (Injective.ι X₁))

omit [HasExt C] in
theorem pbHom_τ₁ : (pbHom s).τ₁ = 𝟙 X₁ := rfl

omit [HasExt C] in
theorem pbHom_τ₃ : (pbHom s).τ₃ = s := rfl

end Pullback

end RamanujanPetersson.EtCompact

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

theorem unitCoord_injective : Function.Injective (unitCoord Λ x) := fun a b h => by
  have h' := congrArg (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).inv.hom h
  change ((constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).hom ≫
      (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).inv).hom a =
    ((constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).hom ≫
      (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).inv).hom b at h'
  rwa [Iso.hom_inv_id] at h'

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GenPt =====
section

/-!
# S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)

* `isC1_of_ringEquiv`: `C₁` transfers along ring isomorphisms;
* **`pt_H_eq_zero_of_C1`**: on `X ≅ Spec κ` with `κ` a `C₁` field containing a primitive `ℓ`-th root of unity
  (`ℓ ≠ char κ`) and `ℓ^m = 0` in `Λ`: `H^(n+2)(X, F) = 0` (`hypL_gal` + `pt_H_eq_zero_of_hypL`);
* `H_ptOf_eq_zero_of_C1`: the same on `Spec κ(y)` for a point `y` with `C₁` residue field;
* `isC1_genField_polynomial`: `κ(η)` of `A¹_k = Spec k[X]` is `C₁` (Tsen, `κ(η) ≅ k(X)`), and
  **`H_genPt_eq_zero`**: `H^(n+2)(Spec κ(η), F) = 0` for `k` algebraically closed, `ℓ ≠ char k`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.Tsen

universe u

section Point

end Point

section Generic

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The constants `k → κ(η)` of `A¹_k`. -/
def genConst : k →+* GenBr.genField k[X] :=
  (GenBr.fracIso k[X] (RatFunc k)).toRingHom.comp (algebraMap k (RatFunc k))

end Generic

end RamanujanPetersson.EtCompact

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

theorem alg_injective : Function.Injective (algebraMap A (SeparableClosure (κ0 A))) := by
  rw [IsScalarTower.algebraMap_eq A (κ0 A) (SeparableClosure (κ0 A)), RingHom.coe_comp]
  exact (algebraMap (κ0 A) _).injective.comp (IsFractionRing.injective A (κ0 A))

section B

end B

end RamanujanPetersson.EtCompact.Chart

end

end

-- ===== S4.Def_RP_EtCompact_Delta =====
section

/-!
# S4-EtCompact: sections with prescribed germs over a closed point (O8c (B), file C6c2)

Hypotheses: `Y` locally noetherian, the stalks of `F` vanish at non-closed points (`hF`), `Gal y` is trivial at
closed points (`hG`).
* `glue2`: gluing along a two-element cover.
* **`exists_delta`**: for a closed `x`, a fibre point `a` of `x̄` over `T` and `m ∈ F_x̄` there is `s ∈ F(T)` with germ
  `m` at `a` and germ `0` at every fibre point over another point of `T`.
* **`exists_ux_eq`**: over a quasi-compact `T`, every section of `x̄_* F_x̄` is `ux x s` for some `s` with
  `ux y s = 0` for all `y ≠ x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- Gluing along a cover by two etale arrows. -/
theorem glue2 {T W T' : Y.Etale} (g : W ⟶ T) (j : T' ⟶ T)
    (hcov : ∀ p : T.left, (∃ w, g.left w = p) ∨ ∃ v, j.left v = p) (z : F.obj.obj (op W))
    (z' : F.obj.obj (op T'))
    (h11 : ∀ (Z : Y.Etale) (u v : Z ⟶ W), u ≫ g = v ≫ g →
      (F.obj.map u.op).hom z = (F.obj.map v.op).hom z)
    (h12 : ∀ (Z : Y.Etale) (u : Z ⟶ W) (v : Z ⟶ T'), u ≫ g = v ≫ j →
      (F.obj.map u.op).hom z = (F.obj.map v.op).hom z')
    (h22 : ∀ (Z : Y.Etale) (u v : Z ⟶ T'), u ≫ j = v ≫ j →
      (F.obj.map u.op).hom z' = (F.obj.map v.op).hom z') :
    ∃ s : F.obj.obj (op T), (F.obj.map g.op).hom s = z ∧ (F.obj.map j.op).hom s = z' := by
  let V : Bool → Y.Etale := fun i => cond i W T'
  let f : ∀ i, V i ⟶ T := fun i => match i with
    | true => g
    | false => j
  let xs : ∀ i, F.obj.obj (op (V i)) := fun i => match i with
    | true => z
    | false => z'
  have hR : Sieve.ofArrows V f ∈ Y.smallEtaleTopology T := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_
    rcases hcov p with ⟨w, hw⟩ | ⟨v, hv⟩
    · exact ⟨true, w, hw⟩
    · exact ⟨false, v, hv⟩
  have hc : ∀ i k (Z : Y.Etale) (gi : Z ⟶ V i) (gk : Z ⟶ V k), gi ≫ f i = gk ≫ f k →
      (F.obj.map gi.op).hom (xs i) = (F.obj.map gk.op).hom (xs k) := by
    intro i k Z gi gk e
    cases i <;> cases k
    · exact h22 Z gi gk e
    · exact (h12 Z gk gi e.symm).symm
    · exact h12 Z gi gk e
    · exact h11 Z gi gk e
  obtain ⟨s, hs, -⟩ := existsUnique_glue F f hR xs hc
  exact ⟨s, hs true, hs false⟩

end RamanujanPetersson.EtCompact.Cech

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

/-- The base-change map `ρ_A : (f_* A)_{s ≫ f} ⟶ A_s`: the germ of `a ∈ A(V ×_Y X)` at `b`. -/
def pushFib (A : EtSh Λ X) :
    (comapPt f s).sheafFiber.obj ((push f Λ).obj A) ⟶ s.point.sheafFiber.obj A :=
  (comapPt f s).presheafFiberDesc (P := ((push f Λ).obj A).obj)
    (fun V b => s.point.toPresheafFiber ((etPull f).obj V) b A.obj)
    (fun _ _ g b => s.point.toPresheafFiber_w ((etPull f).map g) b A.obj)

@[reassoc]
theorem germ_pushFib (A : EtSh Λ X) (V : Y.Etale) (b : (comapPt f s).fiber.obj V) :
    (comapPt f s).toPresheafFiber V b ((push f Λ).obj A).obj ≫ pushFib Λ f s A =
      s.point.toPresheafFiber ((etPull f).obj V) b A.obj :=
  Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

/-- The transpose of `ρ_A` under the skyscraper adjunction is `f_*` of the skyscraper unit. -/
theorem homEquiv_pushFib (A : EtSh Λ X) :
    (comapPt f s).skyscraperSheafAdjunction.homEquiv _ _ (pushFib Λ f s A) =
      (push f Λ).map (s.point.skyscraperSheafAdjunction.unit.app A) := by
  erw [← Equiv.eq_symm_apply]
  refine Point.presheafFiber_hom_ext _ (fun V b => ?_)
  erw [germ_pushFib, Point.skyscraperSheafAdjunction_homEquiv_symm_apply,
    Point.toPresheafFiber_skyscraperPresheafHomEquiv_symm]
  exact (skyUnit_hom_π Λ s A ((etPull f).obj V) b).symm

end Gen

namespace IsEt

end IsEt

end RamanujanPetersson.EtSheaves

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

theorem prd_fib_ext {W T : P.Etale} (x : P) {c c' : (geomPtAt x).point.fiber.obj (prd W T)}
    (h1 : (geomPtAt x).point.fiber.map (prW W T) c = (geomPtAt x).point.fiber.map (prW W T) c')
    (h2 : (geomPtAt x).point.fiber.map (prT W T) c = (geomPtAt x).point.fiber.map (prT W T) c') : c = c' := by
  have e1 : ((geomPtAt x).liftOf c).left ≫ pullback.fst W.hom T.hom =
      ((geomPtAt x).liftOf c').left ≫ pullback.fst W.hom T.hom :=
    congrArg (fun d => ((geomPtAt x).liftOf d).left) h1
  have e2 : ((geomPtAt x).liftOf c).left ≫ pullback.snd W.hom T.hom =
      ((geomPtAt x).liftOf c').left ≫ pullback.snd W.hom T.hom :=
    congrArg (fun d => ((geomPtAt x).liftOf d).left) h2
  exact fiber_ext _ (pullback.hom_ext e1 e2)

end RamanujanPetersson.EtPBC.EtMV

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

instance res_isLeftAdjoint' : (res e Λ).IsLeftAdjoint := (resAdj e Λ).isLeftAdjoint

instance res_preservesFiniteColimits' : PreservesFiniteColimits (res e Λ) := inferInstance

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

variable {W N : P.Etale}

/-- A point of `N ×_P W` on the sheet through its fibre point. -/
theorem sheet_pt {ι : Type*} (σ : ι → (N ⟶ W))
    (hbij : ∀ (y : P) (v : (geomPtAt y).point.fiber.obj N),
      Function.Bijective fun p => (geomPtAt y).point.fiber.map (σ p) v) (u : (prd N W).left) :
    ∃ p, ∃ v : N.left, (shP (σ p)).left v = u := by
  obtain ⟨c, hc⟩ := exists_fib_over (prd N W) u
  obtain ⟨p, hp⟩ := (hbij _ ((geomPtAt ((prd N W).hom u)).point.fiber.map (prW N W) c)).2
    ((geomPtAt ((prd N W).hom u)).point.fiber.map (prT N W) c)
  have hc' : (geomPtAt ((prd N W).hom u)).point.fiber.map (shP (σ p))
      ((geomPtAt ((prd N W).hom u)).point.fiber.map (prW N W) c) = c := by
    refine prd_fib_ext ((prd N W).hom u) ?_ ?_
    · rw [← Functor.map_comp_apply, shP_prW, Functor.map_id_apply]
    · rw [← Functor.map_comp_apply, shP_prT]
      exact hp
  exact ⟨p, _, (fib_left_map (shP (σ p)) _ _).symm.trans ((congrArg (fpt _) hc').trans hc)⟩

/-- **Sheets that biject onto every geometric fibre cover `N ×_P W`.** -/
theorem sheet_cover {ι : Type*} (σ : ι → (N ⟶ W))
    (hbij : ∀ (y : P) (v : (geomPtAt y).point.fiber.obj N),
      Function.Bijective fun p => (geomPtAt y).point.fiber.map (σ p) v) :
    Sieve.ofArrows (fun p => shObj (σ p)) (fun p => shι (σ p)) ∈
      W.left.smallEtaleTopology ((etPull W.hom).obj N) := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 ?_
  obtain ⟨p, v, hv⟩ := sheet_pt σ hbij u
  exact ⟨p, v, hv⟩

end Sheet

section Lift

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

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

theorem cpt_map {T T' : (SX A).Etale} (f : T' ⟶ T) (τ : C.G) (s : (VX A Λ (C.G → V)).obj.obj (op T)) :
    cpt Λ T' τ (((VX A Λ (C.G → V)).obj.map f.op).hom s) = ((VX A Λ V).obj.map f.op).hom (cpt Λ T τ s) :=
  app_map _ f s

theorem cpt_th (T : (SX A).Etale) (σ τ : C.G) (s : (VX A Λ (C.G → V)).obj.obj (op T)) :
    cpt Λ T τ (((th C Λ (indRep (C := C) (V := V) Λ) σ).hom.app (op T)).hom s) = cpt Λ T (σ * τ) s := by
  have h : th C Λ (indRep (C := C) (V := V) Λ) σ ≫
      cMap Λ (LinearMap.proj (R := Λ) (φ := fun _ : C.G => V) τ) =
      cMap Λ (LinearMap.proj (R := Λ) (φ := fun _ : C.G => V) (σ * τ)) := by
    unfold th cMap
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
    show g (σ⁻¹⁻¹ * τ) = g (σ * τ)
    rw [inv_inv]
  exact congrArg (fun φ => (φ.hom.app (op T)).hom s) h

end RamanujanPetersson.EtArtinVan.Lisse

end

end


