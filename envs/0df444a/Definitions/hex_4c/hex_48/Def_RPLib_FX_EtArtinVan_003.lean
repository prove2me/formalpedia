-- Prove2me | Definitions.hex_4c.hex_48.Def_RPLib_FX_EtArtinVan_003
-- name    : RPLib_FX_EtArtinVan_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:38:04.806064+00:00
-- url     : https://prove2.me/theorems/4c4854a0-1740-582f-87af-4941e9b9c1b1
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 003
-- statement:
--   File 003 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Pull`: S4-EtSheaves, part 2: base change of the small etale site and pullback of etale sheaves
--   * `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
--   * `S4.Def_RP_EtSheaves_PullComp`: S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves
--   * `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
--   * `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
--   * `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
--   * `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
--   * `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
--   * `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
--   * `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
--   * `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
--   * `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
--   * `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
--   * `S4.Def_RP_EtCompact_Obs`: S4-EtCompact, part 50: the Galois obstruction of a lift (F5 of plan v5)
--   * `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
--   * `S4.Def_RP_EtCompact_GalLift`: S4-EtCompact, part 44: lifting sections over a field point through Galois-fixed stalk elements (GM1)
--   * `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
--   * `S4.Def_RP_EtCompact_StdSub`: S4-EtCompact, B1a: standard étale subalgebras of a separable closure
--   * `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
--   * `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
--   * `S4.Def_RP_EtSheaves_InertiaFix`: S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`
--   * `S4.Def_RP_EtSheaves_InertiaLift`: S4-EtSheaves, O10c part 2c: lifting an inertia element to the separable closure
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtCompact_Supp`: S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)
--   * `S4.Def_RP_EtCompact_Cop`: S4-EtCompact: finite coproducts of affine etale objects (O8c (B), file C4)
--   * `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
--   * `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
--   * `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
--   * `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
--   * `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--   * `S4.Def_RP_EtCompact_KumForm`: S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)
--   * `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
--   * `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
--   * `S4.Def_RP_EtCompact_Shrink`: S4-EtCompact: shrinking a neighbourhood of a germ (O8c (B), file C6c1)
--   * `S4.Def_RP_EtCompact_R1Gen`: S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve
--   * `S4.Def_RP_EtPBC_A_EGeoB`: S4-EtPBC-A, M4(E), EGeoB: a splitting neighbourhood of a geometric point and its sections
--   * `S4.Def_RP_EtPBC_A_O2M2`: S4-EtPBC-A, O2 (MV route), M2: local vanishing of cohomology classes
--   * `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_4d.hex_be.Def_RPLib_FX_EtArtinVan_001
import Definitions.hex_d1.hex_2a.Def_RPLib_FX_EtArtinVan_002

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 003

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Pull`: S4-EtSheaves, part 2: base change of the small etale site and pullback of etale sheaves
* `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
* `S4.Def_RP_EtSheaves_PullComp`: S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves
* `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
* `S4.Def_RP_EtSheaves_Res`: S4-EtSheaves, part 6: restriction along an etale map
* `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
* `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
* `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
* `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
* `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
* `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
* `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
* `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
* `S4.Def_RP_EtCompact_Obs`: S4-EtCompact, part 50: the Galois obstruction of a lift (F5 of plan v5)
* `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
* `S4.Def_RP_EtCompact_GalLift`: S4-EtCompact, part 44: lifting sections over a field point through Galois-fixed stalk elements (GM1)
* `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
* `S4.Def_RP_EtCompact_StdSub`: S4-EtCompact, B1a: standard étale subalgebras of a separable closure
* `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
* `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
* `S4.Def_RP_EtSheaves_InertiaFix`: S4-EtSheaves, O10c part 2a: an inertia element fixes a prime of `B ⊗[A] R'` over `(0)`
* `S4.Def_RP_EtSheaves_InertiaLift`: S4-EtSheaves, O10c part 2c: lifting an inertia element to the separable closure
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtCompact_Supp`: S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)
* `S4.Def_RP_EtCompact_Cop`: S4-EtCompact: finite coproducts of affine etale objects (O8c (B), file C4)
* `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
* `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
* `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
* `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
* `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
* `S4.Def_RP_EtCompact_KumForm`: S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)
* `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
* `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
* `S4.Def_RP_EtCompact_Shrink`: S4-EtCompact: shrinking a neighbourhood of a germ (O8c (B), file C6c1)
* `S4.Def_RP_EtCompact_R1Gen`: S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve
* `S4.Def_RP_EtPBC_A_EGeoB`: S4-EtPBC-A, M4(E), EGeoB: a splitting neighbourhood of a geometric point and its sections
* `S4.Def_RP_EtPBC_A_O2M2`: S4-EtPBC-A, O2 (MV route), M2: local vanishing of cohomology classes
* `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
-/

set_option autoImplicit false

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

@[simp] theorem etPull_obj_left (V : Y.Etale) : ((etPull f).obj V).left = pullback V.hom f := rfl

@[simp] theorem etPull_obj_hom (V : Y.Etale) :
    ((etPull f).obj V).hom = pullback.snd V.hom f := rfl

@[simp] theorem etPull_map_left {V W : Y.Etale} (g : V ⟶ W) :
    ((etPull f).map g).left = pullback.lift (pullback.fst V.hom f ≫ g.left)
      (pullback.snd V.hom f) (by simp [pullback.condition]) := rfl

/-- `etPull f` lies over base change of `Y`-schemes. -/
def etPullForgetIso :
    etPull f ⋙ Scheme.Etale.forget X ≅ Scheme.Etale.forget Y ⋙ CategoryTheory.Over.pullback f :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro V W g
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

instance : PreservesFiniteLimits (etPull f) := by
  have : PreservesFiniteLimits (etPull f ⋙ Scheme.Etale.forget X) :=
    preservesFiniteLimits_of_natIso (etPullForgetIso f).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (etPull f) (Scheme.Etale.forget X)

set_option backward.isDefEq.respectTransparency false in
/-- A point of `V ×_Y X` lying over a point of `V` hit by `g : W ⟶ V` comes from `W ×_Y X`. -/
theorem etPull_exists_preimage {V W : Y.Etale} (g : W ⟶ V) (w : W.left)
    (z : ((etPull f).obj V).left) (h : g.left w = pullback.fst V.hom f z) :
    ∃ t : ((etPull f).obj W).left, ((etPull f).map g).left t = z := by
  obtain ⟨t, -, ht2⟩ := Scheme.Pullback.exists_preimage_pullback w z h
  have hgw : g.left ≫ V.hom = W.hom := MorphismProperty.Over.w g
  obtain ⟨p, hp1, hp2⟩ : ∃ p : pullback g.left (pullback.fst V.hom f) ⟶ pullback W.hom f,
      p ≫ pullback.fst W.hom f = pullback.fst _ _ ∧
        p ≫ pullback.snd W.hom f = pullback.snd _ _ ≫ pullback.snd V.hom f :=
    ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd V.hom f) (by
      rw [← hgw, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
        Category.assoc]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hp : p ≫ ((etPull f).map g).left = pullback.snd _ _ := by
    rw [etPull_map_left]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hp1, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, hp2]
  refine ⟨p t, (Scheme.Hom.comp_apply p _ t).symm.trans ?_⟩
  exact (congrArg (fun φ : pullback g.left (pullback.fst V.hom f) ⟶ pullback V.hom f => φ t) hp).trans
    ht2

section Sheaves

variable (Λ : Type u) [CommRing Λ]

/-- `etPull f` restricted to affine etale `Y`-schemes. -/
def affPull : Y.AffineEtale ⥤ X.Etale := Scheme.AffineEtale.Spec Y ⋙ etPull f

instance (V : (X.Etale)ᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (affPull f).op V) (ModuleCat.{u} Λ) :=
  hasColimitsOfShape_of_essentiallySmall.{u} _ _

instance (F : (Y.AffineEtale)ᵒᵖ ⥤ ModuleCat.{u} Λ) : (affPull f).op.HasLeftKanExtension F := by
  have : (affPull f).op.HasPointwiseLeftKanExtension F := fun _ => inferInstance
  infer_instance

end Sheaves

section Stalks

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

/-- The constant etale sheaf with value `M`. -/
abbrev constSh (X : Scheme.{u}) (M : ModuleCat.{u} Λ) : EtSh Λ X :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).obj M

/-- The unit sheaf `Λ_X`. -/
abbrev unitSh (X : Scheme.{u}) : EtSh Λ X := constSh Λ X (ModuleCat.of Λ Λ)

section PullConst

end PullConst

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

/-- Base change along a composite: `etPull (g ≫ f) ≅ etPull f ⋙ etPull g`. -/
def etPullCompIso : etPull (g ≫ f) ≅ etPull f ⋙ etPull g :=
  MorphismProperty.Over.pullbackComp g f

end Comp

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

/-- `etComp g ⊣ etPull g`. -/
def etCompAdj : etComp g ⊣ etPull g :=
  MorphismProperty.Over.mapPullbackAdj (P := @Etale) (Q := ⊤) g (inferInstance : Etale g) trivial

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

@[simp] theorem etComp_obj_left (W : U.Etale) : ((etComp g).obj W).left = W.left := rfl

@[simp] theorem etComp_obj_hom (W : U.Etale) : ((etComp g).obj W).hom = W.hom ≫ g := rfl

@[simp] theorem etComp_map_left {W W' : U.Etale} (φ : W ⟶ W') : ((etComp g).map φ).left = φ.left :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `etComp g` preserves compatible families (as `Over.map` does in Mathlib's `Sites/Over`). -/
theorem etComp_compatiblePreserving :
    CompatiblePreserving X.smallEtaleTopology (etComp g) where
  compatible {F Z _ x hx Y₁ Y₂ T f₁ f₂ g₁ g₂ hg₁ hg₂ h} := by
    have h1 : f₁.left ≫ Y₁.hom ≫ g = T.hom := MorphismProperty.Over.w f₁
    have hl : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left := by
      have := congrArg (fun φ : T ⟶ (etComp g).obj Z => φ.left) h
      exact this
    have h2 : f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom := by
      rw [← MorphismProperty.Over.w g₂, ← Category.assoc, ← hl, Category.assoc,
        MorphismProperty.Over.w g₁]
    let W' : U.Etale := etLift g (W := Y₁) T f₁.left h1
    let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left rfl trivial
    let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left h2 trivial
    let e : (etComp g).obj W' ≅ T := MorphismProperty.Over.isoMk (Iso.refl _)
      (by simpa [W', etLift] using h1.symm)
    have e1 : f₁ = e.inv ≫ (etComp g).map g₁' :=
      MorphismProperty.Over.Hom.ext (Category.id_comp f₁.left).symm
    have e2 : f₂ = e.inv ≫ (etComp g).map g₂' :=
      MorphismProperty.Over.Hom.ext (Category.id_comp f₂.left).symm
    have hc := hx g₁' g₂' hg₁ hg₂ (MorphismProperty.Over.Hom.ext hl)
    rw [e1, e2, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, types_comp_apply,
      types_comp_apply]
    exact congrArg (F.obj.map e.inv.op) hc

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

/-- The trace `∑_σ σ(b)`, as an element of `A = B^G`. -/
def trA (b : B) : A :=
  (Algebra.IsInvariant.isInvariant (A := A) (G := G) (∑ σ : G, σ • b) fun τ => smul_sum_smul G τ b).choose

end Trace

section Torsor

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

@[simp] theorem phi_tmul (b b' : B) (σ : G) : phi A G (b ⊗ₜ[A] b') σ = b * σ • b' := rfl

variable {A G} [Fintype G] {n : ℕ} {x y : Fin n → B}

omit [SMulCommClass G A B] in
theorem psi_add (f g : G → B) : psi (A := A) x y (f + g) = psi x y f + psi x y g := by
  simp only [psi, Pi.add_apply, mul_add, Finset.sum_add_distrib, TensorProduct.add_tmul]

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

theorem elt_one {M : ModuleCat.{u} Λ} (m : M) : (elt m).hom 1 = m := by
  simp [elt]

theorem elt_comp {M N : ModuleCat.{u} Λ} (m : M) (f : M ⟶ N) : elt m ≫ f = elt (f.hom m) := by
  ext
  simp [elt]

/-- **Gluing** for sheaves of modules on the small etale site along a covering family of arrows. -/
theorem existsUnique_glue (F : EtSh Λ Z) {U : Z.Etale} {I : Type*} {V : I → Z.Etale} (f : ∀ i, V i ⟶ U)
    (hR : Sieve.ofArrows V f ∈ Z.smallEtaleTopology U) (x : ∀ i, F.obj.obj (op (V i)))
    (hx : ∀ i j (W : Z.Etale) (gi : W ⟶ V i) (gj : W ⟶ V j), gi ≫ f i = gj ≫ f j →
      (F.obj.map gi.op).hom (x i) = (F.obj.map gj.op).hom (x j)) :
    ∃! s, ∀ i, (F.obj.map (f i).op).hom s = x i := by
  have h := (Presieve.isSheafFor_arrows_iff (P := F.obj ⋙ coyoneda.obj (op (ModuleCat.of Λ Λ))) f).1
    ((Presieve.isSheafFor_iff_generate _).2 (F.cond (ModuleCat.of Λ Λ) _ hR))
  obtain ⟨t, ht, hu⟩ := h (fun i => elt (x i)) (fun i j W gi gj e => by
    change elt (x i) ≫ F.obj.map gi.op = elt (x j) ≫ F.obj.map gj.op
    rw [elt_comp, elt_comp, hx i j W gi gj e])
  let t' : ModuleCat.of Λ Λ ⟶ F.obj.obj (op U) := t
  refine ⟨t'.hom 1, fun i => ?_, fun s hs => ?_⟩
  · have h1 : t' ≫ F.obj.map (f i).op = elt (x i) := ht i
    have h2 := congrArg (fun φ : ModuleCat.of Λ Λ ⟶ F.obj.obj (op (V i)) => φ.hom 1) h1
    simpa [elt] using h2
  · have e : elt s = t := hu _ fun i => by
      change elt s ≫ F.obj.map (f i).op = elt (x i)
      rw [elt_comp, hs i]
    change s = t'.hom 1
    rw [← elt_one s]
    exact congrArg (fun φ : ModuleCat.of Λ Λ ⟶ F.obj.obj (op U) => φ.hom 1) e

end Glue

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- **Disjointness** (trivial inertia): `φ ∘ σ = φ ∘ τ` for a map `φ : B → K` to a field forces `σ = τ`. -/
theorem eq_of_comp_eq {K : Type} [Field K] (φ : C.B →+* K) {σ τ : C.G}
    (h : φ.comp (rh C σ) = φ.comp (rh C τ)) : σ = τ := by
  have hQ : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hmem : σ * τ⁻¹ ∈ (RingHom.ker φ).inertia C.G := fun x => by
    show (σ * τ⁻¹) • x - x ∈ RingHom.ker φ
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, mul_smul]
    have := RingHom.congr_fun h (τ⁻¹ • x)
    simpa [smul_inv_smul] using this
  rw [C.inertia_eq_bot (RingHom.ker φ), Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem

/-- The cover `π : Y → X`. -/
abbrev pr : SY C ⟶ SX A := Spec.map (CommRingCat.ofHom (algebraMap A C.B))

/-- `σ_Y = Spec σ : Y → Y`. -/
def act (σ : C.G) : SY C ⟶ SY C := Spec.map (CommRingCat.ofHom (rh C σ))

@[reassoc (attr := simp)]
theorem act_pr (σ : C.G) : act C σ ≫ pr C = pr C := by
  rw [act, ← Spec.map_comp]
  congr 1
  ext a
  exact smul_algebraMap σ a

theorem act_mul (σ τ : C.G) : act C σ ≫ act C τ = act C (σ * τ) := by
  rw [act, act, act, ← Spec.map_comp]
  congr 1
  ext b
  simp [mul_smul]

theorem act_one : act C 1 = 𝟙 _ := by
  rw [act, ← Spec.map_id]
  congr 1
  ext b
  simp

/-- `π` is surjective (lying over). -/
theorem pr_surjective : Function.Surjective (pr C) := by
  intro x
  let x' : PrimeSpectrum A := x
  have := x'.isPrime
  obtain ⟨Q, -, hQ, hQx⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := C.B) x'.asIdeal ⊥
    (Ideal.comap_bot_le_of_injective _ (FaithfulSMul.algebraMap_injective A C.B))
  exact ⟨(⟨Q, hQ⟩ : PrimeSpectrum C.B), PrimeSpectrum.ext hQx⟩

variable {C}

/-- `T ×_X Y` as a scheme. -/
abbrev tpL (T : (SY C).Etale) : Scheme := pullback (T.hom ≫ pr C) (pr C)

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

/-- **Gluing along a covering sieve** for sheaves of modules on the small etale site. -/
theorem existsUnique_glueS (F : EtSh Λ Z) {U : Z.Etale} (R : Sieve U) (hR : R ∈ Z.smallEtaleTopology U)
    (x : ∀ ⦃V : Z.Etale⦄ (f : V ⟶ U), R f → F.obj.obj (op V))
    (hx : ∀ ⦃V₁ V₂ W : Z.Etale⦄ (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) (h₁ : R f₁) (h₂ : R f₂) (g₁ : W ⟶ V₁)
      (g₂ : W ⟶ V₂), g₁ ≫ f₁ = g₂ ≫ f₂ → (F.obj.map g₁.op).hom (x f₁ h₁) = (F.obj.map g₂.op).hom (x f₂ h₂)) :
    ∃! s, ∀ ⦃V : Z.Etale⦄ (f : V ⟶ U) (h : R f), (F.obj.map f.op).hom s = x f h := by
  let y : Presieve.FamilyOfElements (F.obj ⋙ coyoneda.obj (op (ModuleCat.of Λ Λ))) R.arrows := by
    intro V f h
    exact elt (x f h)
  have hy : y.Compatible := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ e
    change elt (x f₁ h₁) ≫ F.obj.map g₁.op = elt (x f₂ h₂) ≫ F.obj.map g₂.op
    rw [elt_comp, elt_comp, hx f₁ f₂ h₁ h₂ g₁ g₂ e]
  obtain ⟨t, ht, hu⟩ := F.property (ModuleCat.of Λ Λ) R hR y hy
  let t' : ModuleCat.of Λ Λ ⟶ F.obj.obj (op U) := t
  refine ⟨t'.hom 1, fun V f h => ?_, fun s hs => ?_⟩
  · have h1 : t' ≫ F.obj.map f.op = elt (x f h) := ht f h
    have h2 := congrArg (fun φ : ModuleCat.of Λ Λ ⟶ F.obj.obj (op V) => φ.hom 1) h1
    simpa [elt] using h2
  · have e : elt s = t := hu _ (by
      intro V f h
      change elt s ≫ F.obj.map f.op = elt (x f h)
      rw [elt_comp, hs f h])
    change s = t'.hom 1
    rw [← elt_one s]
    exact congrArg (fun φ : ModuleCat.of Λ Λ ⟶ F.obj.obj (op U) => φ.hom 1) e

theorem map_map_apply (F : EtSh Λ Z) {U V W : Z.Etale} (f : V ⟶ U) (g : W ⟶ V) (s : F.obj.obj (op U)) :
    (F.obj.map g.op).hom ((F.obj.map f.op).hom s) = (F.obj.map (g ≫ f).op).hom s := by
  rw [op_comp, CategoryTheory.Functor.map_comp]
  rfl

theorem app_map {F G : EtSh Λ Z} (φ : F ⟶ G) {U V : Z.Etale} (f : V ⟶ U) (s : F.obj.obj (op U)) :
    (φ.hom.app (op V)).hom ((F.obj.map f.op).hom s) = (G.obj.map f.op).hom ((φ.hom.app (op U)).hom s) :=
  congrArg (fun g => g.hom s) (φ.hom.naturality f.op)

variable (S : EtSh Λ Z) {ι : Type*} (a b : ι → (S ⟶ S))

/-- Sections on which `a i` and `b i` agree for every `i`. -/
def eqSecSub (U : Z.Etale) : Submodule Λ (S.obj.obj (op U)) where
  carrier := {s | ∀ i, ((a i).hom.app (op U)).hom s = ((b i).hom.app (op U)).hom s}
  add_mem' {s t} hs ht i := by
    simp only [Set.mem_ofPred_eq] at hs ht
    simp only [map_add, hs i, ht i]
  zero_mem' i := by simp
  smul_mem' c s hs i := by
    simp only [Set.mem_ofPred_eq] at hs
    simp only [map_smul, hs i]

end EqSh

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

/-- The constant sheaf `V_X`. -/
abbrev VX (A : Type) [CommRing A] (Λ : Type) [CommRing Λ] (V : Type) [AddCommGroup V] [Module Λ V] :
    EtSh Λ (SX A) :=
  constSh Λ (SX A) (ModuleCat.of Λ V)

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

variable (Λ : Type) [CommRing Λ] (V : Type) [AddCommGroup V] [Module Λ V]

variable {V} (ρ : Representation Λ C.G V)

/-- `ρ(σ⁻¹)` acting on `V_X`. -/
def th (σ : C.G) : VX A Λ V ⟶ VX A Λ V :=
  (constantSheaf (SX A).smallEtaleTopology (ModuleCat.{0} Λ)).map (ModuleCat.ofHom (ρ σ⁻¹))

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

/-- The unit `M ⟶ M_X(V)` of the sheafification. -/
abbrev constUnit (V : X.Etale) : M ⟶ (constSh Λ X M).obj.obj (op V) :=
  (toSheafify X.smallEtaleTopology (constPre M)).app (op V)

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

/-- `Ω` as a `K_U`-algebra through `emb`. -/
def embAlg : Algebra (maxUnram A K) Ω := (emb A K Ω).toRingHom.toAlgebra

attribute [local instance] embAlg

end Abstract

section Generic

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

theorem genPt_eq : genPt A = genericPoint (Spec (CommRingCat.of A)) := by
  haveI : IsDomain (CommRingCat.of A) := ‹IsDomain A›
  exact (genericPoint_eq_bot_of_affine (CommRingCat.of A)).symm

/-- The residue field `κ(η)` of `Spec A` at its generic point. -/
abbrev genField : Type := (Spec (CommRingCat.of A)).residueField (genPt A)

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

theorem aeval_xK_injective : Function.Injective (aeval (R := constField Fq F) (RR.xF Fq F)) :=
  transcendental_iff_injective.1 (transcendental_xK Fq F)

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

theorem extAdjMap_apply (A : C) (B : D) (n : ℕ) (e : Ext (L.obj A) B n) :
    extAdjMap adj A B n e = (Ext.mk₀ (adj.unit.app A)).comp (e.mapExactFunctor R) (zero_add n) :=
  rfl

end RamanujanPetersson.EtCompact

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

end ExtIso

variable (Λ : Type u) [CommRing Λ]

/-- **Etale cohomology** `H^n(X, F) := Ext^n(Λ_X, F)` in sheaves of `Λ`-modules. -/
abbrev H {X : Scheme.{u}} (F : EtSh Λ X) (n : ℕ) : Type u := Ext (unitSh Λ X) F n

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

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)]

variable (E : IntermediateField (X.residueField x0) (SeparableClosure (X.residueField x0)))
  [FiniteDimensional (X.residueField x0) E]

theorem etale_specObj : Etale (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x0) E)) ≫
    X.fromSpecResidueField x0) := by
  haveI := etale_specMap_field (X.residueField x0) E
  infer_instance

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

/-- The generic point inclusion `g : Spec κ(η) ⟶ Spec A`. -/
abbrev gen : Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) ⟶ Spec (CommRingCat.of A) :=
  (Spec (CommRingCat.of A)).fromSpecResidueField (GenBr.genPt A)

/-- The point of `Y = Spec κ(η)`. -/
abbrev x0 : Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) := ptOf (GenBr.genPt A)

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

theorem obs_spec {m : MI} {σ : G} (h : ∃ n, ι n = ρ σ m - m) : ι (obs ρ ι m σ) = ρ σ m - m := by
  unfold obs
  rw [dif_pos h]
  exact h.choose_spec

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

theorem kumPoly_monic {N : ℕ} (hN0 : N ≠ 0) (u : B) : (kumPoly N u).Monic :=
  monic_X_pow_sub_C u hN0

/-- The standard étale pair `(X^N - u, 1)` for units `N`, `u`. -/
def kumPair {N : ℕ} (hN0 : N ≠ 0) (hN : IsUnit (N : B)) {u : B} (hu : IsUnit u) :
    StandardEtalePair B where
  f := kumPoly N u
  monic_f := kumPoly_monic hN0 u
  g := 1
  cond := by
    obtain ⟨v, hv⟩ := hN.mul hu
    refine ⟨C (↑v⁻¹ : B) * X, -C ((N : B) * ↑v⁻¹), 0, ?_⟩
    have hd : derivative (kumPoly N u) = C (N : B) * X ^ (N - 1) := by
      simp [kumPoly, derivative_X_pow]
    have hX : X ^ (N - 1) * X = (X : B[X]) ^ N := pow_sub_one_mul hN0 X
    have hw : (N : B) * u * ↑v⁻¹ = 1 := by rw [← hv]; exact Units.mul_inv v
    rw [hd, pow_zero]
    calc C (N : B) * X ^ (N - 1) * (C (↑v⁻¹ : B) * X) + kumPoly N u * -C ((N : B) * ↑v⁻¹)
        = C ((N : B) * u * ↑v⁻¹) + C ((N : B) * ↑v⁻¹) * (X ^ (N - 1) * X - X ^ N) := by
          simp only [kumPoly, map_mul]; ring
      _ = 1 := by rw [hX, hw, sub_self, mul_zero, add_zero, map_one]

/-- `T^N = u` in `B[T]/(T^N - u)`. -/
theorem root_pow_kum (N : ℕ) (u : B) :
    AdjoinRoot.root (kumPoly N u) ^ N = algebraMap B (AdjoinRoot (kumPoly N u)) u := by
  have h : AdjoinRoot.mk (kumPoly N u) (X ^ N - C u) = 0 := AdjoinRoot.mk_self
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero, ← AdjoinRoot.algebraMap_eq] at h

/-- **The Kummer cover is surjective** on prime spectra. -/
theorem comap_surjective_kum {N : ℕ} (hN0 : N ≠ 0) (u : B) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap B (AdjoinRoot (kumPoly N u)))) := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · intro p
    exact (p.isPrime.ne_top (Subsingleton.elim _ _)).elim
  · have hm := kumPoly_monic hN0 u
    have : Module.Free B (AdjoinRoot (kumPoly N u)) := hm.free_adjoinRoot
    have hne : kumPoly N u ≠ 1 := by
      intro h
      have := congrArg natDegree h
      rw [kumPoly, natDegree_X_pow_sub_C, natDegree_one] at this
      exact hN0 this
    have : Nontrivial (AdjoinRoot (kumPoly N u)) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top (fun h => hne (hm.isUnit_iff.mp h)))
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

end Kummer

section LF

end LF

end RamanujanPetersson.EtCompact.KumEt

end

end

-- ===== S4.Def_RP_EtCompact_GalLift =====
section

/-!
# S4-EtCompact, part 44: lifting sections over a field point through Galois-fixed stalk elements (GM1)

`X` with `X.fromSpecResidueField x0` an isomorphism ("`X = Spec κ(x0)`"), `p : F ⟶ G`, `W : X.Etale`.

* `orbSetoid x0 W`: the orbit relation of `Gal x0` on the fibre of `x̄ = geomPtAt x0` over `W`;
* `inv_app_apply`, `app_injective_of_isIso`: sections and isomorphisms of étale sheaves;
* **`exists_lift_of_fixed`**: a section `q ∈ G(W)` comes from `F(W)` as soon as every germ `q_a` (`a` in the fibre
  over `W`) is the image of a stalk element of `F` fixed by the stabiliser of `a`. Proof: choose orbit
  representatives to build an equivariant map on the fibre, then descend with `descUnit` (`descUnit_natural`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalLift

open RamanujanPetersson.EtSheaves

section Iso

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

theorem inv_app_apply {F G : EtSh Λ X} (φ : F ⟶ G) [IsIso φ] (W : X.Etale) (y : G.obj.obj (op W)) :
    (φ.hom.app (op W)).hom (((inv φ).hom.app (op W)).hom y) = y :=
  congrArg (fun t => (t.hom.app (op W)).hom y) (IsIso.inv_hom_id φ)

theorem app_injective_of_isIso {F G : EtSh Λ X} (φ : F ⟶ G) [IsIso φ] (W : X.Etale) :
    Function.Injective (φ.hom.app (op W)).hom := fun y z h => by
  have hy := congrArg (fun t => (t.hom.app (op W)).hom y) (IsIso.hom_inv_id φ)
  have hz := congrArg (fun t => (t.hom.app (op W)).hom z) (IsIso.hom_inv_id φ)
  exact hy.symm.trans ((congrArg ((inv φ).hom.app (op W)).hom h).trans hz)

end Iso

end RamanujanPetersson.EtCompact.GalLift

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

/-- The map `Spec B' ⟶ Spec B` of an `A`-algebra map `B → B'`. -/
def specEtMap {B B' : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B] [CommRing B'] [Algebra A B']
    [Algebra.Etale A B'] (h : B →ₐ[A] B') : specEt A B' ⟶ specEt A B :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom h.toRingHom))
    ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext h.comp_algebraMap))) trivial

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
/-- In an `A`-subalgebra of `Ω` (algebraic over `K`), the only ideal over `(0)` is `⊥`. -/
theorem eq_bot_of_comap [Algebra.IsAlgebraic K Ω] (S : Subalgebra A Ω) (P : Ideal S)
    (hP : P.comap (algebraMap A S) = ⊥) : P = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  by_contra hx0
  exact Ideal.comap_ne_bot_of_algebraic_mem hx0 hx
    (Subalgebra.isAlgebraic_iff_isAlgebraic_val.2 (isAlgebraic_A K (x : Ω))) hP

theorem hasMap (θ : Ω) (hθ : IsIntegral A θ) (hsep : aeval θ (derivative (minpoly A θ)) ≠ 0) {s : A}
    (hs : algebraMap A Ω s ≠ 0) : (pair θ hθ s).HasMap θ := by
  refine ⟨minpoly.aeval A θ, ?_⟩
  show IsUnit (aeval θ (C s * derivative (minpoly A θ)))
  rw [map_mul, aeval_C]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero hs hsep)

variable [IsIntegrallyClosed A]

variable (K) in
include K in
/-- **The standard étale algebra embeds into `Ω`**. -/
theorem lift_injective (θ : Ω) (hθ : IsIntegral A θ) (s : A) (h : (pair θ hθ s).HasMap θ) :
    Function.Injective ((pair θ hθ s).lift θ h) := by
  haveI : Module.IsTorsionFree A Ω := Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_injective K)
  let Pr := pair θ hθ s
  let Q : StandardEtalePresentation A Pr.Ring :=
    { P := Pr, x := Pr.X, hasMap := Pr.hasMap_X,
      lift_bijective := by rw [Pr.lift_X_left, AlgHom.coe_id]; exact Function.bijective_id }
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨p, n, hpn⟩ := Q.exists_mul_aeval_x_g_pow_eq_aeval_x y
  change y * aeval Pr.X Pr.g ^ n = aeval Pr.X p at hpn
  have h1 : aeval θ p = 0 := by
    have e := congrArg (Pr.lift θ h) hpn
    rw [map_mul, hy, zero_mul, ← aeval_algHom_apply, Pr.lift_X] at e
    exact e.symm
  obtain ⟨r, hr⟩ := minpoly.isIntegrallyClosed_dvd hθ h1
  have h2 : aeval Pr.X p = 0 := by
    rw [hr, map_mul]
    have : aeval Pr.X (minpoly A θ) = 0 := Pr.hasMap_X.1
    rw [this, zero_mul]
  have hu : IsUnit (aeval Pr.X Pr.g ^ n) := Pr.hasMap_X.2.pow n
  exact hu.mul_left_eq_zero.1 (hpn.trans h2)

/-- The image of the standard étale algebra in `Ω`. -/
def sub (θ : Ω) (hθ : IsIntegral A θ) (s : A) (h : (pair θ hθ s).HasMap θ) : Subalgebra A Ω :=
  ((pair θ hθ s).lift θ h).range

theorem aeval_mem_sub (θ : Ω) (hθ : IsIntegral A θ) (s : A) (h : (pair θ hθ s).HasMap θ) (Q : A[X]) :
    aeval θ Q ∈ sub θ hθ s h :=
  (AlgHom.mem_range _).2 ⟨aeval (pair θ hθ s).X Q, by rw [← aeval_algHom_apply, StandardEtalePair.lift_X]⟩

theorem inv_mem_sub (θ : Ω) (hθ : IsIntegral A θ) (s : A) (h : (pair θ hθ s).HasMap θ)
    (hsep : aeval θ (derivative (minpoly A θ)) ≠ 0) (hs : algebraMap A Ω s ≠ 0) :
    (algebraMap A Ω s)⁻¹ ∈ sub θ hθ s h := by
  set P := pair θ hθ s
  let u := P.hasMap_X.2.unit
  have hgu : P.lift θ h (u : P.Ring) = aeval θ P.g := by
    show P.lift θ h (aeval P.X P.g) = _
    rw [← aeval_algHom_apply, P.lift_X]
  have hg : aeval θ P.g = algebraMap A Ω s * aeval θ (derivative (minpoly A θ)) := by
    show aeval θ (C s * derivative (minpoly A θ)) = _
    rw [map_mul, aeval_C]
  have hinv : P.lift θ h (↑u⁻¹ : P.Ring) = (aeval θ P.g)⁻¹ := by
    rw [← hgu]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hm : (aeval θ P.g)⁻¹ ∈ sub θ hθ s h := (AlgHom.mem_range _).2 ⟨_, hinv⟩
  have e : (algebraMap A Ω s)⁻¹ = aeval θ (derivative (minpoly A θ)) * (aeval θ P.g)⁻¹ := by
    rw [hg, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hsep, one_mul]
  rw [e]
  exact Subalgebra.mul_mem _ (aeval_mem_sub θ hθ s h _) hm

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

theorem isIntegral_mk (𝔭 : Ideal S) (x : S) (f : B[X]) (hf : f.Monic) (hfx : aeval x f = 0) :
    IsIntegral B (Ideal.Quotient.mk 𝔭 x) :=
  ⟨f, hf, by rw [← aeval_def, aeval_mk, hfx, map_zero]⟩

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

theorem sep_mem {q p : Ideal S} (h : ¬ p ≤ q) : sep q p ∈ p ∧ sep q p ∉ q := by
  rw [sep, dif_pos h]
  exact Classical.choose_spec (SetLike.not_le_iff_exists.1 h)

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

theorem tauT_tmul (τ : B ≃ₐ[A] B) (b : B) (r : R') : tauT τ (b ⊗ₜ r) = τ b ⊗ₜ r := by
  simp [tauT]

theorem tauT_algebraMap (τ : B ≃ₐ[A] B) (b : B) :
    tauT (R' := R') τ (algebraMap B (B ⊗[A] R') b) = algebraMap B (B ⊗[A] R') (τ b) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, tauT_tmul]

/-- `τ ⊗ 1` moves every element by an element of `𝔮` when `τ` is in the inertia group of `Q`. -/
theorem sub_mem (τ : B ≃ₐ[A] B) (Q : Ideal B) (hτ : ∀ b, τ b - b ∈ Q)
    (𝔮 : Ideal (B ⊗[A] R')) (h𝔮 : ∀ b ∈ Q, b ⊗ₜ[A] (1 : R') ∈ 𝔮) (s : B ⊗[A] R') :
    tauT τ s - s ∈ 𝔮 := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b r =>
    rw [tauT_tmul, ← sub_tmul]
    have e : (τ b - b) ⊗ₜ[A] r = ((τ b - b) ⊗ₜ[A] (1 : R')) * ((1 : B) ⊗ₜ r) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e]
    exact 𝔮.mul_mem_right _ (h𝔮 _ (hτ b))
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact 𝔮.add_mem hx hy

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

theorem algebraMap_injective (𝔭 : Ideal (B ⊗[A] R')) [𝔭.IsPrime]
    (h0 : 𝔭.comap (algebraMap B (B ⊗[A] R')) = ⊥) : Function.Injective (algebraMap B (Fld 𝔭)) := by
  rw [IsScalarTower.algebraMap_eq B (B ⊗[A] R' ⧸ 𝔭) (Fld 𝔭), RingHom.coe_comp]
  refine (IsFractionRing.injective (B ⊗[A] R' ⧸ 𝔭) (Fld 𝔭)).comp ?_
  rw [injective_iff_map_eq_zero]
  intro b hb
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.mem_comap, h0, Ideal.mem_bot] at hb
  exact hb

end RamanujanPetersson.EtSheaves.InertiaLift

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

/-- `g : Spec κ(η) ⟶ Spec A` at the generic point `η`. -/
abbrev gη : Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) ⟶ Spec (CommRingCat.of A) :=
  (Spec (CommRingCat.of A)).fromSpecResidueField (GenBr.genPt A)

end Spec

end SgUnit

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

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]

/-- **Affine refinement**: every point of an étale `V ⟶ Spec A` lies in the image of some `specEt A R`. -/
theorem exists_affine (V : (Spec (CommRingCat.of A)).Etale) (v : V.left) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra.Etale A R) (F : LT.specEt A R ⟶ V)
      (r : (LT.specEt A R).left), F.left r = v := by
  obtain ⟨R, j, _, ⟨r, hr⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := v) (U := ⊤) (by simp)
  have : Etale V.hom := V.prop
  let ψ : Spec R ⟶ Spec (CommRingCat.of A) := j ≫ V.hom
  let φ : CommRingCat.of A ⟶ R := Spec.preimage ψ
  letI : Algebra A R := φ.hom.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap A R)) = ψ := Spec.map_preimage ψ
  have hEt : Etale (Spec.map (CommRingCat.ofHom (algebraMap A R))) := by
    rw [hψ]
    infer_instance
  have hAlg : Algebra.Etale A R :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt)
  exact ⟨R, inferInstance, inferInstance, hAlg, MorphismProperty.Over.homMk j hψ.symm trivial, r, hr⟩

end Spec

end RamanujanPetersson.EtCompact.Supp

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

instance etale_sigmaDesc : Etale (Sigma.desc fun k => (S k).hom) :=
  haveI : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)
  IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance

/-- The coproduct of a finite family of etale objects. -/
def cop : Y.Etale := Scheme.Etale.mk (Sigma.desc fun k => (S k).hom)

/-- The coproduct injections. -/
def copι (k : ι) : S k ⟶ cop S :=
  MorphismProperty.Over.homMk (Sigma.ι (fun k => (S k).left) k) (Sigma.ι_desc _ _)

variable {S} {T : Y.Etale} (g : ∀ k, S k ⟶ T)

/-- The map from the coproduct. -/
def copDesc : cop S ⟶ T :=
  MorphismProperty.Over.homMk (Sigma.desc fun k => (g k).left) (Sigma.hom_ext _ _ fun k => by
    change Sigma.ι (fun k => (S k).left) k ≫ (Sigma.desc fun k => (g k).left) ≫ T.hom =
      Sigma.ι (fun k => (S k).left) k ≫ Sigma.desc fun k => (S k).hom
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
    exact MorphismProperty.Over.w (g k))

variable (S) in
instance isAffine_cop [Finite ι] [∀ k, IsAffine (S k).left] : IsAffine (cop S).left :=
  inferInstanceAs (IsAffine (∐ fun k => (S k).left))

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

/-- The Cech complex of `F` along `f`. -/
abbrev cechC (F : EtSh Λ Y) {V W : Y.Etale} (f : V ⟶ W) : CochainComplex (ModuleCat.{u} Λ) ℕ :=
  (alternatingCofaceMapComplex (ModuleCat.{u} Λ)).obj ((Arrow.mk f).cechNerve.rightOp ⋙ F.obj)

/-- **Cech-exactness** on surjective arrows between affine etale objects. -/
def CechExact (F : EtSh Λ Y) : Prop :=
  ∀ ⦃V W : Y.Etale⦄ (f : V ⟶ W), IsAffine V.left → IsAffine W.left → Function.Surjective f.left →
    ∀ n : ℕ, (cechC Λ F f).ExactAt (n + 1)

variable {Λ}

/-- The `n`-th object of the Cech nerve. -/
abbrev nv {V W : Y.Etale} (f : V ⟶ W) (n : ℕ) : Y.Etale := (Arrow.mk f).cechNerve.obj (op ⦋n⦌)

/-- The map of Cech complexes induced by a map of sheaves. -/
abbrev cechMap {F G : EtSh Λ Y} (φ : F ⟶ G) {V W : Y.Etale} (f : V ⟶ W) : cechC Λ F f ⟶ cechC Λ G f :=
  (alternatingCofaceMapComplex (ModuleCat.{u} Λ)).map
    (Functor.whiskerLeft (Arrow.mk f).cechNerve.rightOp φ.hom)

section Nerve0

end Nerve0

section Sec

variable {S : ShortComplex (EtSh Λ Y)} (hS : S.ShortExact)

/-- Sections over `U`. -/
abbrev secF (U : Y.Etale) : EtSh Λ Y ⥤ ModuleCat.{u} Λ :=
  sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ) ⋙ (evaluation _ _).obj (op U)

include hS in
theorem sec_exact (U : Y.Etale) (x : S.X₂.obj.obj (op U)) (hx : (S.g.hom.app (op U)).hom x = 0) :
    ∃ a, (S.f.hom.app (op U)).hom a = x :=
  (ShortComplex.moduleCat_exact_iff _).1
    (hS.exact.map_of_mono_of_preservesKernel (secF U) hS.mono_f inferInstance) x hx

include hS in
theorem sec_inj (U : Y.Etale) : Function.Injective (S.f.hom.app (op U)).hom := by
  have := hS.mono_f
  have : Mono ((secF U).map S.f) := Functor.map_mono _ _
  exact (ModuleCat.mono_iff_injective _).1 this

theorem sec_fg (U : Y.Etale) (b : S.X₁.obj.obj (op U)) :
    (S.g.hom.app (op U)).hom ((S.f.hom.app (op U)).hom b) = 0 := by
  have h0 : (secF U).map S.f ≫ (secF U).map S.g = 0 := by
    rw [← Functor.map_comp, S.zero, Functor.map_zero]
  exact congrArg (fun φ => φ.hom b) h0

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

theorem mem_orbVals (f : G × G → M) (σ : G) (p : G × G) : ρ σ (f p) ∈ orbVals ρ f :=
  Set.mem_iUnion₂.2 ⟨f p, ⟨p, rfl⟩, σ, rfl⟩

variable (ρ) in
/-- The subgroup generated by `orbVals ρ f`. -/
abbrev orbSub (f : G × G → M) : AddSubgroup M := AddSubgroup.closure (orbVals ρ f)

end Fin

end RamanujanPetersson.EtCompact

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

theorem IsCocycle.map_one {c : G → M} (hc : IsCocycle ρ c) : c 1 = 0 := by
  have h := hc 1 1
  have h1 : ρ 1 (c 1) = c 1 := by rw [MonoidHom.map_one ρ]; rfl
  rw [one_mul, h1] at h
  calc c 1 = (c 1 + c 1) - c 1 := by abel
    _ = c 1 - c 1 := by rw [← h]
    _ = 0 := sub_self _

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

/-- **The class of a short exact sequence vanishes iff it splits** (`S.f` has a retraction). -/
theorem extClass_eq_zero_iff {S : ShortComplex C} (hS : S.ShortExact) :
    hS.extClass = (0 : Ext.{w} S.X₃ S.X₁ 1) ↔ ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  constructor
  · intro h
    have h1 : hS.extClass.comp (Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) = 0 := by rw [Ext.comp_mk₀_id, h]
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS S.X₁ (Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) h1
    obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective S.X₂ S.X₁).2 x₂
    have hr : (Ext.mk₀ (S.f ≫ r) : Ext.{w} S.X₁ S.X₁ 0) = Ext.mk₀ (𝟙 S.X₁) := by
      rw [← Ext.mk₀_comp_mk₀, hx₂]
    exact ⟨r, mk₀_injective _ _ hr⟩
  · rintro ⟨r, hr⟩
    have := hS.extClass_comp_assoc (Ext.mk₀ r) (h := add_zero 1)
    rwa [Ext.mk₀_comp_mk₀, hr, Ext.comp_mk₀_id] at this

section Pullback

variable [EnoughInjectives C] {X₁ X₃ : C}

omit [HasExt C] in
theorem injPres_shortExact (X₁ : C) : (injPres X₁).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι X₁))

variable (s : X₃ ⟶ cokernel (Injective.ι X₁))

/-- The pull-back of the injective presentation along `s : X₃ ⟶ I/X₁`. -/
abbrev pbSES : ShortComplex C :=
  ShortComplex.mk (pullback.lift (Injective.ι X₁) 0 (by rw [cokernel.condition, zero_comp]) :
      X₁ ⟶ pullback (cokernel.π (Injective.ι X₁)) s) (pullback.snd _ _) (pullback.lift_snd _ _ _)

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

theorem app_comm {F G : EtSh Λ Z} {c : F ⟶ F} {c' : G ⟶ G} {ψ : F ⟶ G} (h : c ≫ ψ = ψ ≫ c') (U : Z.Etale)
    (s : F.obj.obj (op U)) :
    (ψ.hom.app (op U)).hom ((c.hom.app (op U)).hom s) = (c'.hom.app (op U)).hom ((ψ.hom.app (op U)).hom s) :=
  congrArg (fun χ : F ⟶ G => (χ.hom.app (op U)).hom s) h

end EqMap

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end TorSec

end RamanujanPetersson.EtSheaves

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

variable [R.PreservesZeroMorphisms]

variable [L.PreservesMonomorphisms]

variable {A : C} {B : D} (eAB : L.obj A ≅ B)

variable [HasExt.{w} C] [HasExt.{w} D]

omit [EnoughInjectives D] in
/-- From `Ext¹`-vanishing to lifting of `Hom` classes through a short exact sequence. -/
theorem lift_of_ext_one (B : D) {S : ShortComplex D} (hS : S.ShortExact)
    (h : ∀ e : Ext.{w} B S.X₁ 1, e = 0) (b : B ⟶ S.X₃) : ∃ a : B ⟶ S.X₂, a ≫ S.g = b := by
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS (Ext.mk₀ b) (zero_add 1) (h _)
  refine ⟨Ext.homEquiv₀ x₂, mk₀_injective _ _ ?_⟩
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hx₂]

end LerayG

open RamanujanPetersson.EtSheaves

universe u

end RamanujanPetersson.EtCompact

end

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

theorem dlog_pow_of {x : Ω} (hx : x ^ d = 1) (n : ℕ) : dlog hζ (x ^ n) = n * dlog hζ x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    have h0 := dlog_epow hζ (0 : ZMod d)
    rwa [epow, ZMod.val_zero, pow_zero] at h0
  | succ n ih =>
    have hxn : (x ^ n) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    rw [pow_succ, dlog_mul_of hζ hxn hx, ih, Nat.cast_succ, add_mul, one_mul]

end Dlog

section Twist

end Twist

section Sum

end Sum

end RamanujanPetersson.EtCompact.KumForm

end

end

-- ===== S4.Def_RP_EtCompact_Cartan =====
section

/-!
# S4-EtCompact: Cartan's lemma (O8c (B), file C5b)

**`H_eq_zero_of_cechExact`**: on an affine scheme `Y`, an etale sheaf `F` that is Cech-exact on surjective arrows
between affine etale objects (`CechExact Λ F`) has `H^(n+1)(Y, F) = 0` for all `n`.

Proof: embed `F` into the injective, Cech-exact sheaf `god Λ F`; the quotient `Q` is Cech-exact (`cechExact_X₃`), global
sections of `god Λ F → Q` are surjective (`sections_surj`), so `H¹(F) = 0`, and `H^(n+2)(F) ≅ H^(n+1)(Q)`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- Lifting global sections along `g` from surjectivity on sections over the terminal object. -/
theorem lift_unit {T : Y.Etale} (hT : IsTerminal T) {X₂ X₃ : EtSh Λ Y} (g : X₂ ⟶ X₃)
    (hs : Function.Surjective (g.hom.app (op T)).hom) (b : unitSh Λ Y ⟶ X₃) :
    ∃ a : unitSh Λ Y ⟶ X₂, a ≫ g = b := by
  let adj := constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} Λ) hT
  obtain ⟨x, hx⟩ := hs ((adj.homEquiv _ _ b).hom 1)
  refine ⟨(adj.homEquiv _ _).symm (elt x), (adj.homEquiv _ _).injective ?_⟩
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  rw [elt_comp, elt_one]
  exact hx

end RamanujanPetersson.EtCompact.Cech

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

/-- **Going-down**: below every prime of `B` lies a prime over `(0)`. -/
theorem exists_prime_le (P₀ : PrimeSpectrum B) :
    ∃ P : PrimeSpectrum B, P.asIdeal ≤ P₀.asIdeal ∧ P.asIdeal.comap (algebraMap A B) = ⊥ := by
  have : P₀.asIdeal.LiesOver (P₀.asIdeal.comap (algebraMap A B)) := ⟨rfl⟩
  obtain ⟨P, hP, hPp, hPl⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal A))
    (q := P₀.asIdeal.comap (algebraMap A B)) P₀.asIdeal bot_le
  exact ⟨⟨P, hPp⟩, hP, hPl.over.symm⟩

end B

end RamanujanPetersson.EtCompact.Chart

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

/-- The open etale sub-object of `W` on an open `U`. -/
def opn (W : X.Etale) (U : W.left.Opens) : X.Etale := Scheme.Etale.mk (U.ι ≫ W.hom)

/-- Its inclusion. -/
def opnι (W : X.Etale) (U : W.left.Opens) : opn W U ⟶ W := MorphismProperty.Over.homMk U.ι rfl

end Opn

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_R1Gen =====
section

/-!
# S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve

`A` a noetherian integrally closed domain of dimension `≤ 1`, `g = gen A : Spec κ(η) ⟶ Spec A`.

* **`isZero_R1_gen`**: the stalk of `R¹g_* N` at `η` vanishes (`GenStalk.epi_push` + `GPtIso.isZero_stalk_cokernel`);
* `eq_genPt`: the only non-closed point of `Spec A` is `η`; `hF_R1`;
* **`H_R1_eq_zero`**: `H^(n+1)(Spec A, R¹g_* N) = 0` when the closed points have trivial Galois groups
  (`Cech.H_eq_zero_of_closed`);
* **`H_push_gen_eq_zero`**: `H^(n+3)(Spec A, g_* N) = 0` given `H²(η, -) = 0` and `R²g_* = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.R1Gen

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac

variable {A : Type} [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]

/-- On a domain of dimension `≤ 1`, the only non-closed point is the generic point. -/
theorem eq_genPt [Ring.KrullDimLE 1 A] (y : Spec (CommRingCat.of A))
    (hy : ¬ IsClosed ({y} : Set (Spec (CommRingCat.of A)))) : y = GenBr.genPt A := by
  by_contra hne
  apply hy
  refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := A) y).2 ?_
  exact Ideal.IsPrime.isMaximal_of_ne_bot y.isPrime fun h => hne (PrimeSpectrum.ext h)

end RamanujanPetersson.EtCompact.R1Gen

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

section Prd

variable (W T : P.Etale)

/-- `W ×_P T` as an etale object. -/
def prd : P.Etale := Scheme.Etale.mk (pullback.snd W.hom T.hom ≫ T.hom)

/-- The first projection. -/
def prW : prd W T ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom T.hom) pullback.condition

/-- The second projection. -/
def prT : prd W T ⟶ T := MorphismProperty.Over.homMk (pullback.snd W.hom T.hom) rfl

end Prd

end RamanujanPetersson.EtPBC.GenGeo

end

end

-- ===== S4.Def_RP_EtPBC_A_O2M2 =====
section

/-!
# S4-EtPBC-A, O2 (MV route), M2: local vanishing of cohomology classes

* `exists_local_lift`: a section of the target of an epimorphism lifts on an etale neighbourhood of any point of
  the geometric fibre;
* `vanish_one`, `vanish_succ`, **`local_vanish`**: every `β ∈ Ext^{q+1}(Λ[Z], F)` dies on an etale neighbourhood
  `a : N ⟶ Z` of any point `z` of the geometric fibre of `Z` over `x` (dimension shifting along the injective
  presentation `0 → F → I → I/F → 0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.EtMV

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ] {P : Scheme.{u}}

instance etsh_enoughInjectives : EnoughInjectives (EtSh Λ P) :=
  haveI : IsGrothendieckAbelian.{u} (EtSh Λ P) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology P (ModuleCat.{u} Λ)
  IsGrothendieckAbelian.enoughInjectives (C := EtSh Λ P)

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.GenGeo RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.EtTr

universe u

variable {P : Scheme.{u}}

section Sheet

variable {W N : P.Etale}

/-- The sheet as a map of etale `W`-schemes into `N ×_P W`. -/
def shι (s : N ⟶ W) : shObj s ⟶ (etPull W.hom).obj N :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 _) s.left (sh_lift_w s)) (pullback.lift_snd _ _ _)

theorem shι_left (s : N ⟶ W) : (shι s).left = pullback.lift (𝟙 _) s.left (sh_lift_w s) := rfl

/-- The same map over `P`. -/
def shP (s : N ⟶ W) : N ⟶ prd N W :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 _) s.left (sh_lift_w s))
    (by show _ ≫ pullback.snd N.hom W.hom ≫ W.hom = _; rw [pullback.lift_snd_assoc, sh_w])

theorem shP_prW (s : N ⟶ W) : shP s ≫ prW N W = 𝟙 N :=
  MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)

theorem shP_prT (s : N ⟶ W) : shP s ≫ prT N W = s :=
  MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)

end Sheet

section Lift

variable {W N : P.Etale}

/-- A map into a sheet, as a map of etale `P`-schemes. -/
def upP {s : N ⟶ W} {V : W.left.Etale} (g : V ⟶ shObj s) : (etComp W.hom).obj V ⟶ N :=
  MorphismProperty.Over.homMk g.left (by
    show g.left ≫ N.hom = V.hom ≫ W.hom
    exact (congrArg (g.left ≫ ·) (sh_w s).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.hom) (MorphismProperty.Over.w g))))

variable (Λ : Type u) [CommRing Λ]

theorem mapc {Y : Scheme.{u}} (F : EtSh Λ Y) {U V V' : Y.Etale} (g : V ⟶ U) (h : V' ⟶ V)
    (s : F.obj.obj (op U)) :
    (F.obj.map (h ≫ g).op).hom s = (F.obj.map h.op).hom ((F.obj.map g.op).hom s) := by
  rw [op_comp, Functor.map_comp]; rfl

theorem compat_of {Y : Scheme.{u}} (F : EtSh Λ Y) {U : Y.Etale} {I : Type*} {V : I → Y.Etale}
    (f : ∀ i, V i ⟶ U) (s : F.obj.obj (op U)) (i j : I) (Z : Y.Etale) (gi : Z ⟶ V i) (gj : Z ⟶ V j)
    (h : gi ≫ f i = gj ≫ f j) :
    (F.obj.map gi.op).hom ((F.obj.map (f i).op).hom s) = (F.obj.map gj.op).hom ((F.obj.map (f j).op).hom s) := by
  rw [← mapc, ← mapc, h]

end Lift

end RamanujanPetersson.EtPBC.EtShap

end

end


