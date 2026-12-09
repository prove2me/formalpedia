-- Prove2me | Definitions.hex_c1.hex_38.Def_RPLib_FX_EtArtinVan_010
-- name    : RPLib_FX_EtArtinVan_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:51:36.977137+00:00
-- url     : https://prove2.me/theorems/c1384b73-e237-52dd-a8d8-6f3485c6d15a
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 010
-- statement:
--   File 010 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_StalkRes`: S4-EtSheaves, part 38: stalks of a restriction, on germs
--   * `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
--   * `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
--   * `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
--   * `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
--   * `S4.Def_RP_EtSheaves_ConstFix`: S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially
--   * `S4.Def_RP_EtSheaves_GenUniq`: S4-EtSheaves, O10f part b: sections of a locally constant sheaf are determined by their generic germs
--   * `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
--   * `S4.Def_RP_EtCompact_CechAff`: S4-EtCompact: the Cech nerve of an arrow between affine etale objects is affine (O8c (B), file C3)
--   * `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--   * `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
--   * `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
--   * `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
--   * `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
--   * `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
--   * `S4.Def_RP_EtPBC_A_EGeoB`: S4-EtPBC-A, M4(E), EGeoB: a splitting neighbourhood of a geometric point and its sections
--   * `S4.Def_RP_EtPBC_A_O2Tr1`: S4-EtPBC-A, O2 M6b (O2Tr1): the trace section of a separated etale `W` of constant degree over an open
--   * `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_f3.hex_1d.Def_RPLib_FX_EtArtinVan_007

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 010

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_StalkRes`: S4-EtSheaves, part 38: stalks of a restriction, on germs
* `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
* `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtSheaves_SkyG`: S4-EtSheaves, part 28: the sheaf of equivariant maps on the fibres of a point
* `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
* `S4.Def_RP_EtSheaves_Unibranch`: S4-EtSheaves, O10c part 1: standard etale algebras over normal domains are unibranch
* `S4.Def_RP_EtSheaves_ConstFix`: S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially
* `S4.Def_RP_EtSheaves_GenUniq`: S4-EtSheaves, O10f part b: sections of a locally constant sheaf are determined by their generic germs
* `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
* `S4.Def_RP_EtCompact_CechAff`: S4-EtCompact: the Cech nerve of an arrow between affine etale objects is affine (O8c (B), file C3)
* `S4.Def_RP_EtCompact_GalCd`: S4-EtCompact, part 36: `H²` of a `C₁` field on discrete `ℓ`-power torsion modules (CC2a)
* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
* `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
* `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
* `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
* `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
* `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
* `S4.Def_RP_EtPBC_A_EGeoB`: S4-EtPBC-A, M4(E), EGeoB: a splitting neighbourhood of a geometric point and its sections
* `S4.Def_RP_EtPBC_A_O2Tr1`: S4-EtPBC-A, O2 M6b (O2Tr1): the trace section of a separated etale `W` of constant degree over an open
* `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
-/

set_option autoImplicit false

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

/-- **Stalks of a restriction along an etale map**, with the germ formula `resFib_germ`. -/
def resFibIso (F : EtSh Λ X) : (t.stalkF Λ).obj ((res g Λ).obj F) ≅ ((t.map g).stalkF Λ).obj F :=
  (LinearEquiv.ofBijective (resFib g t Λ F).hom
    ⟨resFib_injective g t Λ F, resFib_surjective g t Λ F⟩).toModuleIso

theorem resFibIso_hom (F : EtSh Λ X) : (resFibIso g t Λ F).hom = resFib g t Λ F := rfl

theorem resFibIso_inv_germ (F : EtSh Λ X) (W : U.Etale) (b : t.point.fiber.obj W)
    (z : F.obj.obj (op ((etComp g).obj W))) :
    (resFibIso g t Λ F).inv.hom ((t.map g).point.toPresheafFiber ((etComp g).obj W) (liftX g t b) F.obj z) =
      t.point.toPresheafFiber W b ((res g Λ).obj F).obj z := by
  rw [← resFib_germ]
  exact congrArg (fun φ => φ.hom (t.point.toPresheafFiber W b ((res g Λ).obj F).obj z))
    (resFibIso g t Λ F).hom_inv_id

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

variable (Λ : Type u) [CommRing Λ]

theorem stalkAut_id {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)} (hτ : τ ≫ s.pt = s.pt)
    (e : τ = 𝟙 _) : s.stalkAut Λ τ hτ = 𝟙 _ := by
  subst e
  simp only [stalkAut, autHom_id]
  exact GrothendieckTopology.Point.Hom.sheafFiber_id _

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

/-- The action of `τ` on a germ: `τ^*` sends the germ of `z` at the lift `a` to its germ at `τ ≫ a`. -/
theorem stalkAut_toPresheafFiber (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω))
    (hτ : τ ≫ s.pt = s.pt) (F : EtSh Λ X) (U : X.Etale) (a : s.point.fiber.obj U) (z : F.val.obj (op U)) :
    ((s.stalkAut Λ τ hτ).app F).hom (s.point.toPresheafFiber U a F.val z) =
      s.point.toPresheafFiber U ((s.autHom τ hτ).hom.app U a) F.val z := by
  change (s.point.toPresheafFiber U a F.val ≫ (s.autHom τ hτ).presheafFiber.app F.val).hom z = _
  rw [GrothendieckTopology.Point.Hom.presheafFiber_app,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc (hφ := _)]

/-- If `τ ≫ a = a` then `τ^*` fixes the germ of every section at `a`. -/
theorem stalkAut_fix (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω))
    (hτ : τ ≫ s.pt = s.pt) (F : EtSh Λ X) (U : X.Etale) (a : s.point.fiber.obj U) (z : F.val.obj (op U))
    (h : τ ≫ (s.liftOf a).left = (s.liftOf a).left) :
    ((s.stalkAut Λ τ hτ).app F).hom (s.point.toPresheafFiber U a F.val z) =
      s.point.toPresheafFiber U a F.val z := by
  rw [stalkAut_toPresheafFiber, s.autHom_app_eq τ hτ a h]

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

theorem liftPt_map (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt) :
    (liftPt s l).map (pr C) = s := by
  show GeomPt.mk s.Ω (l ≫ pr C) = s
  rw [hl]

section Act

variable (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C)

theorem liftPt_comp (hl : l ≫ pr C = s.pt) (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt) :
    τ ≫ ((liftPt s l).map (pr C)).pt = ((liftPt s l).map (pr C)).pt :=
  (by rw [hl]; exact hτ : τ ≫ l ≫ pr C = l ≫ pr C)

end Act

end RamanujanPetersson.EtSheaves.TorSec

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

/-- **The sheaf of equivariant maps** `U ↦ {β : Φ.fiber.obj U → M | β ∘ act σ = ρ σ ∘ β}`. -/
def skyG : EtSh Λ X := ⟨skyPre Φ act Λ ρ, isSheaf_skyPre Φ act Λ ρ⟩

/-- Evaluation on the fibre: `germ_a β ↦ β a`. -/
def evG : Φ.sheafFiber.obj (skyG Φ act Λ ρ) ⟶ ModuleCat.of Λ M :=
  Φ.presheafFiberDesc (P := skyPre Φ act Λ ρ) (fun U a => ModuleCat.ofHom (evAt Φ act Λ ρ U a))
    (fun _ _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem germ_evG (U : X.Etale) (a : Φ.fiber.obj U) :
    Φ.toPresheafFiber U a (skyPre Φ act Λ ρ) ≫ evG Φ act Λ ρ = ModuleCat.ofHom (evAt Φ act Λ ρ U a) :=
  Φ.toPresheafFiber_presheafFiberDesc _ _ U a

theorem evG_germ (U : X.Etale) (a : Φ.fiber.obj U) (β : eqSub Φ act Λ ρ U) :
    (evG Φ act Λ ρ).hom ((Φ.toPresheafFiber U a (skyPre Φ act Λ ρ)).hom β) = β.1 a :=
  congrArg (fun g => g.hom β) (germ_evG Φ act Λ ρ U a)

section Unit

variable (F : EtSh Λ X)
  (ρF : Γ → ((Φ.sheafFiber (A := ModuleCat.{u} Λ)).obj F →ₗ[Λ] (Φ.sheafFiber (A := ModuleCat.{u} Λ)).obj F))
  (hF : ∀ (σ : Γ) (U : X.Etale) (a : Φ.fiber.obj U) (z : F.obj.obj (op U)),
    (Φ.toPresheafFiber U ((act σ).app U a) F.obj).hom z = ρF σ ((Φ.toPresheafFiber U a F.obj).hom z))

/-- Germs of a section, as an equivariant map. -/
def germAt (U : X.Etale) : F.obj.obj (op U) →ₗ[Λ] eqSub Φ act Λ ρF U where
  toFun z := ⟨fun a => (Φ.toPresheafFiber U a F.obj).hom z, (mem_eqSub Φ act Λ ρF _).2 fun σ a => hF σ U a z⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

/-- **The unit** `F ⟶ skyG(F_Φ)`: a section goes to its germs. -/
def unitG : F ⟶ skyG Φ act Λ ρF :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (germAt Φ act Λ F ρF hF U.unop)
      naturality := fun U V f => ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (funext fun a =>
        congrArg (fun g => g.hom z) (Φ.toPresheafFiber_w f.unop a F.obj))) }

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

/-- **Functoriality of `skyG`** in equivariant maps `f : M → N`. -/
def skyMap : skyG Φ act Λ ρ ⟶ skyG Φ act Λ ρN :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (eqMap Φ act Λ ρ ρN f hf U.unop)
      naturality := fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

/-- `evG ∘ (skyMap f)_Φ = f ∘ evG`. -/
theorem skyMap_evG_apply (v : (Φ.sheafFiber (A := ModuleCat.{u} Λ)).obj (skyG Φ act Λ ρ)) :
    (evG Φ act Λ ρN).hom ((Φ.sheafFiber.map (skyMap Φ act Λ ρ ρN f hf)).hom v) =
      f ((evG Φ act Λ ρ).hom v) := by
  obtain ⟨U, a, β, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := (skyG Φ act Λ ρ).obj) v
  change (evG Φ act Λ ρN).hom ((Φ.toPresheafFiber U a (skyG Φ act Λ ρ).obj ≫
    Φ.presheafFiber.map (skyMap Φ act Λ ρ ρN f hf).hom).hom β) = _
  rw [Φ.toPresheafFiber_naturality]
  refine (evG_germ Φ act Λ ρN U a _).trans ?_
  exact congrArg f (evG_germ Φ act Λ ρ U a β).symm

end Map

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

variable [IsDomain B] [IsIntegrallyClosed B]

section Main

end Main

/-- HEADLINE (generic form): two primes over `(0)` below a common prime coincide. -/
theorem eq_of_le_of_comap_eq_bot (x : S) (f : B[X]) (hf : f.Monic) (hfx : aeval x f = 0)
    (hd : IsUnit (aeval x (derivative f)))
    (hgen : ∀ s : S, ∃ p : B[X], ∃ u : S, IsUnit u ∧ s * u = aeval x p)
    {𝔮 𝔭₁ 𝔭₂ : Ideal S} [𝔮.IsPrime] [𝔭₁.IsPrime] [𝔭₂.IsPrime]
    (h₁ : 𝔭₁ ≤ 𝔮) (h₂ : 𝔭₂ ≤ 𝔮)
    (h₁0 : 𝔭₁.comap (algebraMap B S) = ⊥) (h₂0 : 𝔭₂.comap (algebraMap B S) = ⊥) :
    𝔭₁ = 𝔭₂ := by
  have heq := minpoly_eq_of_le x f hf hfx hd h₁ h₂ h₁0 h₂0
  exact le_antisymm (le_of_minpoly_eq x f hf hfx hgen h₁0 h₂0 heq)
    (le_of_minpoly_eq x f hf hfx hgen h₂0 h₁0 heq.symm)

/-- HEADLINE: a standard etale algebra over an integrally closed domain is unibranch: two primes
lying over `(0)` and contained in a common prime coincide. -/
theorem unibranch (P : StandardEtalePresentation B S)
    {𝔮 𝔭₁ 𝔭₂ : Ideal S} [𝔮.IsPrime] [𝔭₁.IsPrime] [𝔭₂.IsPrime]
    (h₁ : 𝔭₁ ≤ 𝔮) (h₂ : 𝔭₂ ≤ 𝔮)
    (h₁0 : 𝔭₁.comap (algebraMap B S) = ⊥) (h₂0 : 𝔭₂.comap (algebraMap B S) = ⊥) :
    𝔭₁ = 𝔭₂ :=
  eq_of_le_of_comap_eq_bot P.x P.f P.monic_f P.hasMap.1 P.hasMap.isUnit_derivative_f
    (fun s => by
      obtain ⟨p, n, e⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
      exact ⟨p, _, P.hasMap.2.pow n, e⟩) h₁ h₂ h₁0 h₂0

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

variable {X Y : Scheme.{u}} (g : Y ⟶ X) [Etale g]

/-- If `g^* F` is constant, every element of `F_(t ≫ g)` is a germ at the lift `t` over `Y → X`. -/
theorem exists_germ_of_triv (F : EtSh Λ X) (M : ModuleCat.{u} Λ) (e : (pull g Λ).obj F ≅ constSh Λ Y M)
    (t : GeomPt Y) (v : ((t.map g).stalkF Λ).obj F) :
    ∃ z : F.obj.obj (op ((etComp g).obj (etId Y))),
      ((t.map g).point.toPresheafFiber ((etComp g).obj (etId Y)) (liftX g t t.top) F.obj).hom z = v := by
  let e' : constSh Λ Y M ≅ (res g Λ).obj F := e.symm ≪≫ (pullIsoRes g Λ).app F
  let E : (t.stalkF Λ).obj ((res g Λ).obj F) ≅ M := (t.stalkF Λ).mapIso e'.symm ≪≫ constStalkIso Λ t M
  let w := (resFibIso g t Λ F).inv.hom v
  refine ⟨(e'.hom.hom.app (op (etId Y))).hom ((constUnit M (etId Y)).hom (E.hom.hom w)), ?_⟩
  have hw : ((t.stalkF Λ).map e'.hom).hom ((constStalkIso Λ t M).inv.hom (E.hom.hom w)) = w := by
    change (E.hom ≫ E.inv).hom w = w
    rw [E.hom_inv_id]
    rfl
  have h1 := stalkMap_constGerm e'.hom t (E.hom.hom w)
  have h2 := resFib_germ g t Λ F (etId Y) t.top
    ((e'.hom.hom.app (op (etId Y))).hom ((constUnit M (etId Y)).hom (E.hom.hom w)))
  have h3 : (resFib g t Λ F).hom w = v := by
    change ((resFibIso g t Λ F).inv ≫ (resFibIso g t Λ F).hom).hom v = v
    rw [Iso.inv_hom_id]
    rfl
  exact h2.symm.trans ((congrArg (resFib g t Λ F).hom (h1.symm.trans hw)).trans h3)

/-- An automorphism `τ` of `Spec Ω` fixing the geometric point `t` of a trivialising `Y` acts trivially on
`F_(t ≫ g)`. -/
theorem stalkAut_triv_eq_id (F : EtSh Λ X) (M : ModuleCat.{u} Λ) (e : (pull g Λ).obj F ≅ constSh Λ Y M)
    (t : GeomPt Y) (τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω))
    (hτ : τ ≫ (t.map g).pt = (t.map g).pt) (hfix : τ ≫ t.pt = t.pt) :
    (((t.map g).stalkAut Λ τ hτ).app F).hom = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨z, rfl⟩ := exists_germ_of_triv g F M e t v
  exact GeomPt.stalkAut_fix (t.map g) Λ τ hτ F _ (liftX g t t.top) z hfix

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GenUniq =====
section

/-!
# S4-EtSheaves, O10f part b: sections of a locally constant sheaf are determined by their generic germs

Let `x0 : X` lie in every nonempty open subset of `X` (a generic point) and `G` be a locally constant etale sheaf on
`X`. A section `d ∈ G(W)` over an etale `W → X` whose germs at all lifts of the geometric point `geomPtAt x0` vanish is
zero (`eq_zero_of_germ`); hence two sections with the same generic germs are equal (`eq_of_germ`).

Proof: near any `w ∈ W` take a chart `U → X` trivialising `G`, `G|_U ≅ M_U`; on `W ×_X U` the section `d` becomes a
section of the constant sheaf `M`, which is locally (on some `V1 ∋` a point over `w`) a constant `n ∈ M`. The image of
`V1` in `X` is a nonempty open, so it meets `x0`; the germ of `d` at a lift of `geomPtAt x0` through `V1` is `n`, so
`n = 0`. Thus `d` vanishes on a covering of `W`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace GenUniq

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X)

/-- **Local vanishing**: a section of a locally constant sheaf with zero germs at all lifts of the generic geometric
point vanishes on an etale neighbourhood of every point. -/
theorem exists_zero_nbhd (hgen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O) {G : EtSh Λ X}
    (hG : IsLocConst Λ G) (W : X.Etale) (d : G.obj.obj (op W))
    (h : ∀ a : (geomPtAt x0).point.fiber.obj W, ((geomPtAt x0).point.toPresheafFiber W a G.obj).hom d = 0)
    (w : W.left) :
    ∃ (V : X.Etale) (g : V ⟶ W) (v : V.left), (G.obj.map g.op).hom d = 0 ∧ g.left v = w := by
  obtain ⟨U, v, hv, M, ⟨e⟩⟩ := hG (W.hom w)
  obtain ⟨p, hp1, -⟩ := Scheme.Pullback.exists_preimage_pullback w v hv.symm
  let V0 : U.left.Etale := (etPull U.hom).obj W
  let g0 : (etComp U.hom).obj V0 ⟶ W :=
    MorphismProperty.Over.homMk (pullback.fst W.hom U.hom) pullback.condition trivial
  let E : (res U.hom Λ).obj G ≅ constSh Λ U.left M := ((pullIsoRes U.hom Λ).app G).symm ≪≫ e
  let d0 : ((res U.hom Λ).obj G).obj.obj (op V0) := (G.obj.map g0.op).hom d
  obtain ⟨V1, g1, v1, ⟨n, hn⟩, hv1⟩ := (mem_smallEtale_iff V0 _).1
    (Presheaf.imageSieve_mem U.left.smallEtaleTopology (toSheafify U.left.smallEtaleTopology (constPre M))
      ((E.hom.hom.app (op V0)).hom d0)) p
  let d1 : ((res U.hom Λ).obj G).obj.obj (op V1) := (((res U.hom Λ).obj G).obj.map g1.op).hom d0
  have hn' : (E.hom.hom.app (op V1)).hom d1 = (constUnit M V1).hom n := by
    rw [app_map]
    exact hn.symm
  -- a lift of the generic geometric point through `V1`
  have hne : (Set.range ((etComp U.hom).obj V1).hom).Nonempty := ⟨_, v1, rfl⟩
  obtain ⟨v', hv'⟩ := hgen _ ((etComp U.hom).obj V1).hom.isOpenMap.isOpen_range hne
  have hu' : U.hom (V1.hom v') = (geomPtAt x0).center := by
    rw [center_geomPtAt, ← hv']
    rfl
  obtain ⟨t, ht, htx⟩ := exists_geomPt_lift (Y := U.left) (X := X) U.hom (geomPtAt x0) (V1.hom v') hu'
  obtain ⟨b1⟩ := t.exists_fiber V1 v' ht.symm
  rw [← htx] at h
  -- the germ of `d1` at `b1` vanishes
  have h1 : (t.point.toPresheafFiber V1 b1 ((res U.hom Λ).obj G).obj).hom d1 = 0 := by
    apply resFib_injective U.hom t Λ G
    refine (resFib_germ U.hom t Λ G V1 b1 d1).trans (Eq.trans ?_ (map_zero _).symm)
    have h3 : ((t.map U.hom).point.toPresheafFiber ((etComp U.hom).obj V1) (liftX U.hom t b1) G.obj).hom
        ((G.obj.map ((etComp U.hom).map g1 ≫ g0).op).hom d) =
        ((t.map U.hom).point.toPresheafFiber W
          ((t.map U.hom).point.fiber.map ((etComp U.hom).map g1 ≫ g0) (liftX U.hom t b1)) G.obj).hom d :=
      congrArg (fun φ => φ.hom d) (GrothendieckTopology.Point.toPresheafFiber_w
        (Φ := (t.map U.hom).point) ((etComp U.hom).map g1 ≫ g0) (liftX U.hom t b1) G.obj)
    exact (congrArg ((t.map U.hom).point.toPresheafFiber ((etComp U.hom).obj V1) (liftX U.hom t b1) G.obj).hom
      (map_map_apply G g0 ((etComp U.hom).map g1) d)).trans (h3.trans (h _))
  -- hence the constant `n` is zero
  have h4 : (constStalkIso Λ t M).inv.hom n = 0 := by
    have h7 : (constStalkIso Λ t M).inv.hom n =
        (t.point.toPresheafFiber V1 b1 (constSh Λ U.left M).obj).hom ((constUnit M V1).hom n) :=
      (congrArg (fun φ => φ.hom n) (constUnit_germ t M V1 b1)).symm
    have h5 : (t.point.toPresheafFiber V1 b1 (constSh Λ U.left M).obj).hom ((E.hom.hom.app (op V1)).hom d1) =
        (t.point.presheafFiber.map E.hom.hom).hom
          ((t.point.toPresheafFiber V1 b1 ((res U.hom Λ).obj G).obj).hom d1) :=
      (congrArg (fun φ => φ.hom d1) (GrothendieckTopology.Point.toPresheafFiber_naturality
        (Φ := t.point) E.hom.hom V1 b1)).symm
    exact h7.trans ((congrArg (t.point.toPresheafFiber V1 b1 (constSh Λ U.left M).obj).hom hn'.symm).trans
      (h5.trans ((congrArg (t.point.presheafFiber.map E.hom.hom).hom h1).trans (map_zero _))))
  have hn0 : n = 0 := (iso_inv_eq_zero (constStalkIso Λ t M) n).1 h4
  have hd1 : d1 = 0 := by
    have h6 : (E.hom.hom.app (op V1)).hom d1 = 0 :=
      hn'.trans ((congrArg (constUnit M V1).hom hn0).trans (map_zero _))
    have key : (E.inv.hom.app (op V1)).hom ((E.hom.hom.app (op V1)).hom d1) = d1 :=
      congrArg (fun φ => (φ.hom.app (op V1)).hom d1) E.hom_inv_id
    exact key.symm.trans ((congrArg (E.inv.hom.app (op V1)).hom h6).trans (map_zero _))
  refine ⟨(etComp U.hom).obj V1, (etComp U.hom).map g1 ≫ g0, v1, ?_, ?_⟩
  · exact (map_map_apply G g0 ((etComp U.hom).map g1) d).symm.trans hd1
  · change pullback.fst W.hom U.hom (g1.left v1) = w
    exact (congrArg (fun z => pullback.fst W.hom U.hom z) hv1).trans hp1

end GenUniq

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

theorem good_map {U V : X.Etale} (g : V ⟶ U) {z : F.obj.obj (op U)} {y : G.obj.obj (op U)}
    (hy : Good x0 f U z y) : Good x0 f V ((F.obj.map g.op).hom z) ((G.obj.map g.op).hom y) := fun a =>
  (germ_map x0 G g a y).trans ((hy _).trans (congrArg f (germ_map x0 F g a z).symm))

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

/-- **`uC` is an epimorphism** when every point has an etale neighbourhood with at most one point over `Y`. -/
theorem epi_uC (hloc : ∀ (V : X.Etale) (v : V.left), ∃ (V' : X.Etale) (f : V' ⟶ V) (v' : V'.left),
    f.left v' = v ∧ ∀ a b : ((etPull g).obj V').left, a = b) : Epi (uC g M) := by
  have : Sheaf.IsLocallySurjective (uC g M) := ⟨fun {V} t => (mem_smallEtale_iff V _).2 fun v => by
    obtain ⟨V', f, v', hv', hsub⟩ := hloc V v
    obtain ⟨n, hn⟩ := eq_constUnit M hsub ((((push g Λ).obj (constSh Λ Y M)).obj.map f.op).hom t)
    exact ⟨V', f, v', ⟨(constUnit M V').hom n, (uC_constUnit g M V' n).trans hn.symm⟩, hv'⟩⟩
  exact (Sheaf.isLocallySurjective_iff_epi' (φ := uC g M)).1 this

end General

section Spec

end Spec

end SgUnit

end RamanujanPetersson.EtCompact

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

/-- Extra codegeneracies pass to products of cosimplicial modules. -/
def ExtraCodeg.ofPi {ι : Type w} (K : ι → SimplexCategory ⥤ ModuleCat.{w} Λ)
    (e : ∀ i, ExtraCodeg (K i)) : ExtraCodeg (∏ᶜ K : SimplexCategory ⥤ ModuleCat.{w} Λ) where
  h n := (piObjIso K ⦋n + 1⦌).hom ≫ Limits.Pi.map (fun i => (e i).h n) ≫ (piObjIso K ⦋n⦌).inv
  h_δ₀ n := by
    rw [← cancel_mono (piObjIso K ⦋n⦌).hom]
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    have h0 := (e i).h_δ₀ n
    dsimp only [CosimplicialObject.δ] at h0 ⊢
    simp only [Category.assoc, piObjIso_inv_comp_π, Limits.Pi.map_π, piObjIso_hom_comp_π,
      piObjIso_hom_comp_π_assoc, Category.id_comp, NatTrans.naturality_assoc, h0, Category.comp_id]
  h_δ_succ n j := by
    rw [← cancel_mono (piObjIso K ⦋n + 1⦌).hom]
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    have h1 := (e i).h_δ_succ n j
    dsimp only [CosimplicialObject.δ] at h1 ⊢
    simp only [Category.assoc, piObjIso_inv_comp_π, piObjIso_inv_comp_π_assoc, Limits.Pi.map_π,
      Limits.Pi.map_π_assoc, piObjIso_hom_comp_π, piObjIso_hom_comp_π_assoc,
      NatTrans.naturality, NatTrans.naturality_assoc, h1]

end Transfer

section Sky

end Sky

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

end Gen

variable {Y : Scheme.{u}} {V W : Y.Etale} (f : V ⟶ W)

/-- **The objects of the Cech nerve of an arrow between affine etale objects are affine.** -/
theorem isAffine_nerve [IsAffine V.left] [IsAffine W.left] (n : ℕ) :
    IsAffine (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f)).left := by
  induction n with
  | zero =>
    have : IsIso (WidePullback.π (fun _ : Fin 1 => f) 0).left :=
      Functor.map_isIso (Scheme.Etale.forget Y ⋙ CategoryTheory.Over.forget Y) _
    exact IsAffine.of_isIso (WidePullback.π (fun _ : Fin 1 => f) 0).left
  | succ n ih =>
    have hP := (nerve_isPullback f n).map (Scheme.Etale.forget Y ⋙ CategoryTheory.Over.forget Y)
    have : IsAffine (pullback (WidePullback.base (fun _ : Fin (n + 1) => f)).left f.left) := inferInstance
    let e := hP.isoPullback
    exact @IsAffine.of_isIso _ _ e.hom (Iso.isIso_hom e) this

theorem isAffine_cechNerve [IsAffine V.left] [IsAffine W.left] (n : ℕ) :
    IsAffine ((Arrow.mk f).cechNerve.obj (op ⦋n⦌)).left :=
  isAffine_nerve f n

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

/-- **`H² = 0` on discrete `ℓ`-power torsion representations** of a compact group with `HypL ℓ`. -/
theorem h2_lcCob [CompactSpace G] (l : ℕ) [hl : Fact l.Prime] (hL : HypL l G) (n : ℕ) (hρ : IsDiscreteRep ρ)
    (hM : ∀ m : M, (l ^ n) • m = 0) {f : G × G → M} (hf : IsLocallyConstant f)
    (hc : ∀ g h j : G, f (g * h, j) + f (g, h) = ρ g (f (h, j)) + f (g, h * j)) :
    ∃ a : G → M, IsLocallyConstant a ∧ ∀ g h : G, f (g, h) = ρ g (a h) - a (g * h) + a g := by
  let _ := orbAct ρ f
  have : Finite (orbVals ρ f) := (orbVals_finite hρ hf).to_subtype
  have hM0 : ∀ m : orbSub ρ f, (l ^ n) • m = 0 := fun m => Subtype.ext (by simpa using hM (m : M))
  have : Finite (orbSub ρ f) := AddCommGroup.finite_of_fg_isAddTorsion (orbSub ρ f) fun m =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨l ^ n, pow_pos hl.out.pos n, hM0 m⟩
  have hact : LcAct G (orbSub ρ f) := fun m =>
    IsLocallyConstant.desc _ Subtype.val (hρ.lc_orbit (m : M)) Subtype.val_injective
  let f0 : G × G → orbSub ρ f := fun p => ⟨f p, AddSubgroup.subset_closure (self_mem_orbVals f p)⟩
  have hf0 : IsLocallyConstant f0 := IsLocallyConstant.desc _ Subtype.val hf Subtype.val_injective
  have hc0 : IsCocycle₂ f0 := fun g h j => Subtype.ext (hc g h j)
  obtain ⟨b, hb, hfb⟩ := cd_le_one_of_nsmul l hL n (orbSub ρ f) hM0 hact hf0 hc0
  exact ⟨fun g => (b g : M), hb.comp Subtype.val, fun g h => congrArg Subtype.val (hfb g h)⟩

end Fin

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

/-- **`R¹R N`**: the cokernel of `R I → R (I/N)`. -/
abbrev R1 (R : D ⥤ C) (N : D) : C := cokernel (pushπ R N)

/-- `R N → R I → R (I/N)`. -/
abbrev presI (R : D ⥤ C) [R.PreservesZeroMorphisms] (N : D) : ShortComplex C :=
  ShortComplex.mk (R.map (Injective.ι N)) (pushπ R N) (by
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])

end LerayG

open RamanujanPetersson.EtSheaves

universe u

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

/-- `κ(η)` of `A¹_k` is `C₁` (Tsen). -/
theorem isC1_genField_polynomial : IsC1 (GenBr.genField k[X]) :=
  isC1_of_ringEquiv (GenBr.fracIso k[X] (RatFunc k)) (isC1_ratFunc k)

theorem genConst_injective : Function.Injective (genConst k) :=
  (GenBr.fracIso k[X] (RatFunc k)).injective.comp (algebraMap k (RatFunc k)).injective

end Generic

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_CurveHn =====
section

/-!
# S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)

* `gal_closed`: closed points of a finite type `k`-algebra (`k` algebraically closed) have trivial Galois groups
  (Mathlib `residueFieldIsoBase`);
* **`H_add_three_eq_zero`**: `H^(n+3)(Spec A, Λ) = 0` for a noetherian integrally closed domain of dimension `≤ 1`
  with `H²(η, -) = 0`, `R²g_* = 0` and Galois-trivial closed points (`R1Gen.H_push_gen_eq_zero` +
  `SgUnit.unitIsoPush`);
* **`A1.H_add_three_eq_zero`**, **`Gm.H_add_three_eq_zero`**: the hypotheses hold for `k[X]`, `k[X]_X` (Tsen +
  `R2Gen.isZero_R1_qt_of_C1`);
* **`P1.H_add_three_eq_zero`**: `H^(n+3)(P¹, Λ) = 0` (`P1.subsingleton_h_add_three`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen
  RamanujanPetersson.EtCompact.GenFrac

section Closed

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

include k

theorem isAlgClosed_residue (y : Spec (CommRingCat.of A)) (hy : IsClosed ({y} : Set (Spec (CommRingCat.of A)))) :
    IsAlgClosed ((Spec (CommRingCat.of A)).residueField y) := by
  have := locallyOfFiniteType_spec k A
  exact IsAlgClosed.of_ringEquiv k _
    (residueFieldIsoBase (Spec.map (CommRingCat.ofHom (algebraMap k A))) y hy).symm.commRingCatIsoToRingEquiv

end Closed

section Curves

end Curves

end RamanujanPetersson.EtCompact.CurveHn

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

/-- **Key lemma**: Mathlib's stalk isomorphism `(f^*F)_s ≅ F_{s ≫ f}` is `ψ(η_F) ≫ ρ_{f^*F}`. -/
theorem comapIso_hom_app (F : EtSh Λ Y) :
    (s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f) (ModuleCat.{u} Λ)).hom.app F =
      (comapPt f s).sheafFiber.map ((pullAdj f Λ).unit.app F) ≫ pushFib Λ f s ((pull f Λ).obj F) := by
  have h := unit_conjugateEquiv_symm ((pullAdj f Λ).comp s.point.skyscraperSheafAdjunction)
    (comapPt f s).skyscraperSheafAdjunction
    (s.point.skyscraperSheafFunctorCompSheafPushforwardContinuous (etPull f)
      (etPull_coverPreserving f) (ModuleCat.{u} Λ)).hom F
  apply ((comapPt f s).skyscraperSheafAdjunction.homEquiv _ _).injective
  erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine h.symm.trans ?_
  erw [Adjunction.comp_unit_app]
  simp only [Point.skyscraperSheafFunctorCompSheafPushforwardContinuous, Iso.refl_hom,
    NatTrans.id_app, Category.assoc]
  erw [Category.comp_id]
  erw [Functor.map_comp, Adjunction.unit_naturality_assoc,
    ← (comapPt f s).skyscraperSheafAdjunction.homEquiv_unit,
    homEquiv_pushFib]

end Gen

namespace IsEt

end IsEt

end RamanujanPetersson.EtSheaves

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

/-- `l ∤ #KF` when `l ≠ char k`. -/
theorem not_dvd_card (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
    [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]
    (l : ℕ) [hlp : Fact l.Prime] (hl : (l : k) ≠ 0) :
    ¬ l ∣ Fintype.card (constField E (Fun E α)) := by
  intro hdvd
  obtain ⟨p, -, n, hp, hcard⟩ := FiniteField.card' (constField E (Fun E α))
  have hp0 : ((p : ℕ) : constField E (Fun E α)) = 0 := by
    have h := FiniteField.cast_card_eq_zero (constField E (Fun E α))
    rw [hcard, Nat.cast_pow] at h
    exact pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 n.pos) |>.1 h
  rw [hcard] at hdvd
  have hlp' : l = p := (Nat.prime_dvd_prime_iff_eq hlp.out hp).1 (hlp.out.dvd_of_dvd_pow hdvd)
  apply hl
  have h1 := congrArg (algebraMap (constField E (Fun E α)) (AlgebraicClosure (RatFunc k))) hp0
  rw [map_natCast, map_zero, ← hlp'] at h1
  apply (algebraMap k (AlgebraicClosure (RatFunc k))).injective
  rw [map_natCast, map_zero]
  exact h1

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

theorem kbar_eq_range {z : AlgebraicClosure (RatFunc k)}
    (hz : z ∈ JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k))) :
    ∃ c, algebraMap k (AlgebraicClosure (RatFunc k)) c = z := by
  obtain ⟨N, hN, h⟩ := exists_pow_eq_self (K := constField E (Fun E α)) hz
  exact exists_algebraMap_eq_of_isIntegral (isIntegral_of_pow_eq_self hN h)

/-- `k ≃ k̄` (the algebraic closure of the constant field `KF` inside `Ω`). -/
noncomputable def sigmaK : k ≃+* JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)) :=
  RingEquiv.ofBijective ((algebraMap k (AlgebraicClosure (RatFunc k))).codRestrict _
    (algebraMap_mem_kbar (Fp := Fp) E α))
    ⟨RingHom.injective _, fun z => by
      obtain ⟨c, hc⟩ := kbar_eq_range (Fp := Fp) E α z.2
      exact ⟨c, Subtype.ext hc⟩⟩

theorem coe_sigmaK (c : k) : (sigmaK (Fp := Fp) E α c : AlgebraicClosure (RatFunc k)) =
    algebraMap k (AlgebraicClosure (RatFunc k)) c := rfl

theorem aeval_mem_Fbar (p : k[X]) :
    aeval (xO k) p ∈ JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) := by
  have hx : xO k ∈ JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) := by
    have h1 : xO k = algebraMap (Fun E α) (AlgebraicClosure (RatFunc k))
        (algebraMap (RatFunc E) (Fun E α) RatFunc.X) := by
      change _ = ratE E RatFunc.X
      rw [← RatFunc.algebraMap_X, ratE, JacComplete.ratHom_algebraMap, aeval_X]
    rw [h1]; exact IntermediateField.algebraMap_mem _ _
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact IntermediateField.subset_adjoin _ _ (algebraMap_mem_kbar (Fp := Fp) E α a)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact mul_mem (IntermediateField.subset_adjoin _ _ (algebraMap_mem_kbar (Fp := Fp) E α a))
      (pow_mem hx _)

/-- `F̄ = Fun · k̄` and `L = k(X)⟮α⟯` have the same elements. -/
theorem mem_Fbar_iff (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)))
    (hL : L = (RatFunc k)⟮α⟯) (z : AlgebraicClosure (RatFunc k)) :
    z ∈ JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) ↔ z ∈ L := by
  have hαL : α ∈ L := by rw [hL]; exact mem_adjoin_simple_self _ _
  constructor
  · intro hz
    have hle : (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))).toSubfield
        ≤ L.toSubfield := by
      rw [JacFrob.Fbar, adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨⟨w, hw⟩, rfl⟩ | hw)
      · have hle2 : (Fun E α).toSubfield ≤ L.toSubfield := by
          rw [Fun, adjoin_toSubfield, Subfield.closure_le]
          rintro y (⟨r, rfl⟩ | hy)
          · exact ratE_mem E L r
          · rw [Set.mem_singleton_iff.1 hy]; exact hαL
        exact hle2 hw
      · obtain ⟨c, rfl⟩ := kbar_eq_range (Fp := Fp) E α hw
        rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))]
        exact IntermediateField.algebraMap_mem L _
    exact hle hz
  · intro hz
    have hle : L.toSubfield ≤
        (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))).toSubfield := by
      rw [hL, adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨r, rfl⟩ | hw)
      · rw [← RatFunc.num_div_denom r, map_div₀, algebraMap_poly_eq_aeval, algebraMap_poly_eq_aeval]
        exact div_mem (aeval_mem_Fbar (Fp := Fp) E α _) (aeval_mem_Fbar (Fp := Fp) E α _)
      · rw [Set.mem_singleton_iff.1 hw]
        exact IntermediateField.algebraMap_mem _ (⟨α, mem_adjoin_simple_self _ _⟩ : Fun E α)
    exact hle hz

end Fixed

end Main

end RamanujanPetersson.EtArtinVan.Desc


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

/-- **A neighbourhood through which all points of the `W j` over `x̄` factor.** -/
theorem exists_split (x : P) {J : Type u} [Finite J] (W : J → P.Etale) [∀ j, QuasiCompact (W j).hom] :
    ∃ (T : P.Etale) (t : (geomPtAt x).point.fiber.obj T) (τ : ∀ p : FibPts x W, T ⟶ W p.1),
      IsAffine T.left ∧ ∀ p, (geomPtAt x).point.fiber.map (τ p) t = p.2 := by
  have := finite_fibPts x W
  obtain ⟨j', a, hj'⟩ := exists_common_nbhd (geomPtAt x)
    (fun p : FibPts x W => (⟨W p.1, p.2⟩ : Nbhd (geomPtAt x)))
  exact ⟨j'.1, j'.2, fun p => (a p).1, hj', fun p => (a p).2⟩

section Prd

end Prd

end RamanujanPetersson.EtPBC.GenGeo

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.GenGeo RamanujanPetersson.EtPBC.GenAlg RamanujanPetersson.EtPBC.EtMV

universe u

variable {P : Scheme.{u}}

section Agr

end Agr

/-- **A splitting neighbourhood over `U₀` with pairwise distinct sheets.** -/
theorem exists_split_inj (U₀ : P.Opens) (W : P.Etale) [QuasiCompact W.hom] [IsSeparated W.hom] (x : P)
    (hx : x ∈ U₀) :
    ∃ (T : P.Etale) (t : (geomPtAt x).point.fiber.obj T) (τ : (geomPtAt x).point.fiber.obj W → (T ⟶ W)),
      (∀ v : T.left, T.hom v ∈ U₀) ∧ (∀ p, (geomPtAt x).point.fiber.map (τ p) t = p) ∧
      ∀ (y : P) (v : (geomPtAt y).point.fiber.obj T) (p q : (geomPtAt x).point.fiber.obj W),
        (geomPtAt y).point.fiber.map (τ p) v = (geomPtAt y).point.fiber.map (τ q) v → p = q := by
  classical
  have hfin := finite_fiber W x
  obtain ⟨T₀, t₀, τ₀, -, hτ₀⟩ := exists_split x (fun _ : PUnit.{u+1} => W)
  let τ' : (geomPtAt x).point.fiber.obj W → (T₀ ⟶ W) := fun p => τ₀ ⟨PUnit.unit, p⟩
  have hτ' : ∀ p, (geomPtAt x).point.fiber.map (τ' p) t₀ = p := fun p => hτ₀ ⟨PUnit.unit, p⟩
  let O : Set T₀.left := T₀.hom ⁻¹' (U₀ : Set P) ∩
    ⋂ (p : (geomPtAt x).point.fiber.obj W) (q : (geomPtAt x).point.fiber.obj W),
      {v | p ≠ q → v ∉ agr (τ' p) (τ' q)}
  have hO : IsOpen O := by
    refine (U₀.isOpen.preimage T₀.hom.continuous).inter
      (isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => ?_)
    by_cases hpq : p = q
    · have e : {v : T₀.left | p ≠ q → v ∉ agr (τ' p) (τ' q)} = Set.univ := by
        ext v; simp [hpq]
      rw [e]; exact isOpen_univ
    · have e : {v : T₀.left | p ≠ q → v ∉ agr (τ' p) (τ' q)} = (agr (τ' p) (τ' q))ᶜ := by
        ext v; simp [hpq]
      rw [e]; exact (isClosed_agr _ _).isOpen_compl
  have ht₀O : fpt x t₀ ∈ O := by
    refine ⟨?_, Set.mem_iInter.2 fun p => Set.mem_iInter.2 fun q => fun hpq hm => hpq ?_⟩
    · show T₀.hom (fpt x t₀) ∈ U₀
      rw [fib_over]; exact hx
    · have e := (mem_agr_iff (τ' p) (τ' q) x t₀).1 hm
      rwa [hτ', hτ'] at e
  let OO : T₀.left.Opens := ⟨O, hO⟩
  obtain ⟨t, ht, -⟩ := exists_lift_fib (opnι T₀ OO) x t₀ (⟨fpt x t₀, ht₀O⟩ : OO)
    (Scheme.Opens.ι_apply OO ⟨fpt x t₀, ht₀O⟩)
  refine ⟨opn T₀ OO, t, fun p => opnι T₀ OO ≫ τ' p, fun v => ?_, fun p => ?_, fun y v p q hpq => ?_⟩
  · exact (show (opnι T₀ OO).left v ∈ O from opnι_mem T₀ OO v).1
  · rw [Functor.map_comp_apply, ht, hτ']
  · rw [Functor.map_comp_apply, Functor.map_comp_apply] at hpq
    have hm := (mem_agr_iff (τ' p) (τ' q) y _).2 hpq
    rw [fib_left_map] at hm
    by_contra hne
    have hv := (show (opnι T₀ OO).left (fpt y v) ∈ O from opnι_mem T₀ OO (fpt y v)).2
    exact (Set.mem_iInter.1 (Set.mem_iInter.1 hv p) q) hne hm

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.GenGeo RamanujanPetersson.EtPBC.GenAlg RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.EtTr

universe u

variable {P : Scheme.{u}}

section Sheet

variable {W N : P.Etale}

theorem bij_of [QuasiCompact W.hom] {T L M₀ : P.Etale} (n : ℕ)
    (hn : ∀ y : P, Nat.card ((geomPtAt y).point.fiber.obj W) = n) (x : P)
    (τ : (geomPtAt x).point.fiber.obj W → (T ⟶ W))
    (hinj : ∀ (y : P) (v : (geomPtAt y).point.fiber.obj T) (p q : (geomPtAt x).point.fiber.obj W),
      (geomPtAt y).point.fiber.map (τ p) v = (geomPtAt y).point.fiber.map (τ q) v → p = q)
    (c : L ⟶ M₀) (e : M₀ ⟶ T) (y : P) (v : (geomPtAt y).point.fiber.obj L) :
    Function.Bijective fun p => (geomPtAt y).point.fiber.map (c ≫ e ≫ τ p) v := by
  have := finite_fiber W y
  refine Function.Injective.bijective_of_nat_card_le (fun p q hpq => hinj y
    ((geomPtAt y).point.fiber.map e ((geomPtAt y).point.fiber.map c v)) p q ?_) ((hn y).trans (hn x).symm).le
  simpa only [Functor.map_comp_apply] using hpq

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

theorem cpt_bijective (T : (SX A).Etale) :
    Function.Bijective (fun s (τ : C.G) => cpt (C := C) (V := V) Λ T τ s) :=
  bijective_proj (constantSheaf (SX A).smallEtaleTopology (ModuleCat.{0} Λ) ⋙
    sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op T)) C.G V

theorem cpt_ext (T : (SX A).Etale) {s s' : (VX A Λ (C.G → V)).obj.obj (op T)}
    (h : ∀ τ : C.G, cpt Λ T τ s = cpt Λ T τ s') : s = s' :=
  (cpt_bijective (C := C) (V := V) Λ T).1 (funext h)

end RamanujanPetersson.EtArtinVan.Lisse

end

end


