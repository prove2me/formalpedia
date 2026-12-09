-- Prove2me | Definitions.hex_10.hex_c2.Def_RPLib_FX_EtArtinVan_030
-- name    : RPLib_FX_EtArtinVan_030
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:09:43.085875+00:00
-- url     : https://prove2.me/theorems/10c2a134-4f50-5c49-a77a-707a03ba90bd
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 030
-- statement:
--   File 030 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_FVRes`: S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse
--   * `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
--   * `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
--   * `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
--   * `S4.Def_RP_EtCompact_GalLift`: S4-EtCompact, part 44: lifting sections over a field point through Galois-fixed stalk elements (GM1)
--   * `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
--   * `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
--   * `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_a7.hex_84.Def_RPLib_FX_EtArtinVan_016
import Definitions.hex_28.hex_95.Def_RPLib_FX_EtArtinVan_017

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 030

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_FVRes`: S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse
* `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
* `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
* `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
* `S4.Def_RP_EtCompact_GalLift`: S4-EtCompact, part 44: lifting sections over a field point through Galois-fixed stalk elements (GM1)
* `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
* `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
* `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_FVRes =====
section

/-!
# S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse

For `T` etale over `Y`, restriction along the section `ι 1` is an isomorphism `F_V(T) ≅ V_X(T)` (`eT`: a section of
`F_V` is determined by `s(1)`, and `τ ↦ ρ(τ⁻¹) v` glues to a section of `F_V`, `glueV`). These are natural in `T`, so
`π^* F_V ≅ π^* V_X ≅ V_Y` (`resIso`, `pullIso`), and `F_V` is lisse for finite `V` since `π` is surjective
(`isLisse_FV`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ] {V : Type}
  [AddCommGroup V] [Module Λ V] (ρ : Representation Λ C.G V)

/-- **`π^* F_V ≅ V_Y`.** -/
def pullIso : (pull (pr C) Λ).obj (FV C Λ ρ) ≅ constSh Λ (SY C) (ModuleCat.of Λ V) :=
  (pullIsoRes (pr C) Λ).app _ ≪≫ resIso Λ ρ ≪≫ ((pullIsoRes (pr C) Λ).app _).symm ≪≫
    pullConst Λ (pr C) (ModuleCat.of Λ V)

end RamanujanPetersson.EtSheaves.TorSec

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

/-- **The stalk of `F_V` at `t ≫ π` is `V`.** -/
def stalkFV (t : GeomPt (SY C)) : ((t.map (pr C)).stalkF Λ).obj (FV C Λ ρ) ≅ ModuleCat.of Λ V :=
  (resFibIso (pr C) t Λ (FV C Λ ρ)).symm ≪≫ (t.stalkF Λ).mapIso (resIso Λ ρ) ≪≫
    resFibIso (pr C) t Λ (VX A Λ V) ≪≫ constStalkIso Λ (t.map (pr C)) (ModuleCat.of Λ V)

/-- **`stalkFV⁻¹ v` is the germ of `unitFV v`.** -/
theorem stalkFV_inv (t : GeomPt (SY C)) (v : V) :
    (stalkFV Λ ρ t).inv.hom v = (t.map (pr C)).point.toPresheafFiber (tx (etId (SY C)))
      (liftX (pr C) t t.top) (FV C Λ ρ).obj (unitFV Λ ρ v) := by
  let z : (VX A Λ V).obj.obj (op (tx (etId (SY C)))) := (constUnit (ModuleCat.of Λ V) (tx (etId (SY C)))).hom v
  have h1 : (constStalkIso Λ (t.map (pr C)) (ModuleCat.of Λ V)).inv.hom v =
      (t.map (pr C)).point.toPresheafFiber (tx (etId (SY C))) (liftX (pr C) t t.top) (VX A Λ V).obj z :=
    (congrArg (fun φ => φ.hom v)
      (constUnit_germ (t.map (pr C)) (ModuleCat.of Λ V) (tx (etId (SY C))) (liftX (pr C) t t.top))).symm
  have h2 := resFibIso_inv_germ (pr C) t Λ (VX A Λ V) (etId (SY C)) t.top z
  have h3 : ((t.stalkF Λ).map (resIso Λ ρ).inv).hom
      (t.point.toPresheafFiber (etId (SY C)) t.top ((res (pr C) Λ).obj (VX A Λ V)).obj z) =
      t.point.toPresheafFiber (etId (SY C)) t.top ((res (pr C) Λ).obj (FV C Λ ρ)).obj (unitFV Λ ρ v) :=
    congrArg (fun φ => φ.hom z)
      (t.point.toPresheafFiber_naturality (resIso Λ ρ).inv.hom (etId (SY C)) t.top)
  have h4 := resFib_germ (pr C) t Λ (FV C Λ ρ) (etId (SY C)) t.top (unitFV Λ ρ v)
  calc (stalkFV Λ ρ t).inv.hom v
      = (resFib (pr C) t Λ (FV C Λ ρ)).hom (((t.stalkF Λ).map (resIso Λ ρ).inv).hom
          ((resFibIso (pr C) t Λ (VX A Λ V)).inv.hom
            ((constStalkIso Λ (t.map (pr C)) (ModuleCat.of Λ V)).inv.hom v))) := rfl
    _ = (resFib (pr C) t Λ (FV C Λ ρ)).hom (((t.stalkF Λ).map (resIso Λ ρ).inv).hom
          (t.point.toPresheafFiber (etId (SY C)) t.top ((res (pr C) Λ).obj (VX A Λ V)).obj z)) := by
        rw [h1, h2]
    _ = (resFib (pr C) t Λ (FV C Λ ρ)).hom
          (t.point.toPresheafFiber (etId (SY C)) t.top ((res (pr C) Λ).obj (FV C Λ ρ)).obj (unitFV Λ ρ v)) := by
        rw [h3]
    _ = _ := h4

/-- **Equivariance**: `τ` with `τ ≫ t = t ≫ g_Y` acts on the stalk of `F_V` by `ρ g`. -/
theorem stalkAut_stalkFV_inv (t : GeomPt (SY C)) (g : C.G)
    (τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω))
    (hτ : τ ≫ (t.map (pr C)).pt = (t.map (pr C)).pt) (hl : τ ≫ t.pt = t.pt ≫ act C g) (v : V) :
    (((t.map (pr C)).stalkAut Λ τ hτ).app (FV C Λ ρ)).hom ((stalkFV Λ ρ t).inv.hom v) =
      (stalkFV Λ ρ t).inv.hom (ρ g v) := by
  rw [stalkFV_inv, stalkFV_inv, GeomPt.stalkAut_toPresheafFiber]
  have ha : ((t.map (pr C)).autHom τ hτ).hom.app (tx (etId (SY C))) (liftX (pr C) t t.top) =
      (t.map (pr C)).point.fiber.map (actE g) (liftX (pr C) t t.top) := Over.OverMorphism.ext hl
  rw [ha, ← map_actE_unitFV]
  exact (congrArg (fun φ => φ.hom (unitFV Λ ρ v))
    ((t.map (pr C)).point.toPresheafFiber_w (actE g) (liftX (pr C) t t.top) (FV C Λ ρ).obj)).symm

end RamanujanPetersson.EtSheaves.TorSec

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

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

theorem galFV_eq_iff {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (x : SX A)
    (l : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ SY C) (hl : l ≫ pr C = (geomPtAt x).pt) (σ : Gal x) (g : C.G) :
    galFV x l hl σ = g ↔ galSpec x σ ≫ l = l ≫ act C g :=
  actOfL_eq_iff _ l hl (galSpec x σ) (galSpec_comp x σ) g

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

/-- **At the generic point, `galFV = resL ∘ genToPi1`**: the Galois action on `F_V` factors through `π₁`. -/
theorem galFV_gen (σ : Gal (genPt A)) :
    galFV (genPt A) (lGen A K L hL) (hlGen A K L hL) σ = resL A K L hL (genToPi1 A K σ) := by
  refine (galFV_eq_iff _ _ _ σ _).2 ?_
  change Spec.map (CommRingCat.ofHom (σ : SeparableClosure (genField A) →+* SeparableClosure (genField A))) ≫
      Spec.map (CommRingCat.ofHom (gam A K L hL)) =
    Spec.map (CommRingCat.ofHom (gam A K L hL)) ≫
      Spec.map (CommRingCat.ofHom (rh (coverOf A K L hL) (resL A K L hL (genToPi1 A K σ))))
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
  exact (genEmb_genToPi1 A K σ _).symm.trans (congrArg (genEmb A K) (resL_spec A K L hL _ _).symm)

end RamanujanPetersson.EtSheaves.TorSec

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

end Map

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] (Λ : Type u) [CommRing Λ]

/-- **Sheaves over a field, full faithfulness**: morphisms `F ⟶ G` are the `Gal(Ω/κ(x0))`-equivariant maps
`F_x̄ → G_x̄` of stalks. -/
def specField_homEquiv (F G : EtSh Λ X) :
    (F ⟶ G) ≃ {f : stalk Λ F x0 →ₗ[Λ] stalk Λ G x0 //
      ∀ σ : Gal x0, f ∘ₗ galRep Λ F x0 σ = galRep Λ G x0 σ ∘ₗ f} where
  toFun φ := ⟨(((geomPtAt x0).stalkF Λ).map φ).hom, galRep_natural Λ φ x0⟩
  invFun f := descUnit x0 Λ F ≫ skyMap (geomPtAt x0).point (galAct x0) Λ
    (fun σ => galRep Λ F x0 σ) (fun σ => galRep Λ G x0 σ) f.1 f.2 ≫ inv (descUnit x0 Λ G)
  left_inv φ := by
    change descUnit x0 Λ F ≫ skyMap (geomPtAt x0).point (galAct x0) Λ
      (fun σ => galRep Λ F x0 σ) (fun σ => galRep Λ G x0 σ) (((geomPtAt x0).stalkF Λ).map φ).hom
      (galRep_natural Λ φ x0) ≫ inv (descUnit x0 Λ G) = φ
    rw [← Category.assoc, ← descUnit_natural, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  right_inv f := by
    apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    change (((geomPtAt x0).stalkF Λ).map (descUnit x0 Λ F ≫ skyMap (geomPtAt x0).point (galAct x0) Λ
      (fun σ => galRep Λ F x0 σ) (fun σ => galRep Λ G x0 σ) f.1 f.2 ≫ inv (descUnit x0 Λ G))).hom v = f.1 v
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [inv_descUnit_apply]
    refine (skyMap_evG_apply (geomPtAt x0).point (galAct x0) Λ _ _ _ _ _).trans ?_
    exact congrArg f.1 (descUnit_evG x0 Λ F v)

end RamanujanPetersson.EtSheaves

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

end Iso

variable {X : Scheme.{u}} (x0 : X)

variable [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ] {F G : EtSh Λ X} (p : F ⟶ G)

/-- **Lifting over a field point (GM1)**: `q ∈ G(W)` comes from `F(W)` when every germ `q_a` is the image of a
stalk element of `F` fixed by the stabiliser of `a`. -/
theorem exists_lift_of_fixed (W : X.Etale) (q : G.obj.obj (op W))
    (h : ∀ a : (geomPtAt x0).point.fiber.obj W, ∃ m : stalk Λ F x0,
      (∀ σ : Gal x0, (galAct x0 σ).app W a = a → galRep Λ F x0 σ m = m) ∧
      (((geomPtAt x0).stalkF Λ).map p).hom m = ((geomPtAt x0).point.toPresheafFiber W a G.obj).hom q) :
    ∃ f : F.obj.obj (op W), (p.hom.app (op W)).hom f = q := by
  classical
  let S := orbSetoid x0 W
  let rep : (geomPtAt x0).point.fiber.obj W → (geomPtAt x0).point.fiber.obj W :=
    fun a => (Quotient.mk S a).out
  have hrep : ∀ a, ∃ σ : Gal x0, (galAct x0 σ).app W (rep a) = a := fun a => Quotient.mk_out (s := S) a
  have hrep_eq : ∀ (τ : Gal x0) a, rep ((galAct x0 τ).app W a) = rep a := fun τ a =>
    congrArg Quotient.out (Quotient.sound (s := S)
      ⟨τ⁻¹, by rw [← galAct_mul, inv_mul_cancel, galAct_one]⟩)
  let sg : (geomPtAt x0).point.fiber.obj W → Gal x0 := fun a => (hrep a).choose
  have hsg : ∀ a, (galAct x0 (sg a)).app W (rep a) = a := fun a => (hrep a).choose_spec
  let m0 : (geomPtAt x0).point.fiber.obj W → stalk Λ F x0 := fun a => (h (rep a)).choose
  have hm0fix : ∀ a (σ : Gal x0), (galAct x0 σ).app W (rep a) = rep a → galRep Λ F x0 σ (m0 a) = m0 a :=
    fun a => (h (rep a)).choose_spec.1
  have hm0 : ∀ a, (((geomPtAt x0).stalkF Λ).map p).hom (m0 a) =
      ((geomPtAt x0).point.toPresheafFiber W (rep a) G.obj).hom q := fun a => (h (rep a)).choose_spec.2
  have hm0eq : ∀ (τ : Gal x0) a, m0 ((galAct x0 τ).app W a) = m0 a := fun τ a => by
    show (h (rep ((galAct x0 τ).app W a))).choose = (h (rep a)).choose
    rw [hrep_eq τ a]
  let β : (geomPtAt x0).point.fiber.obj W → stalk Λ F x0 := fun a => galRep Λ F x0 (sg a) (m0 a)
  have hβ : β ∈ eqSub (geomPtAt x0).point (galAct x0) Λ (fun σ => galRep Λ F x0 σ) W := by
    rw [mem_eqSub]
    intro τ a
    show galRep Λ F x0 (sg ((galAct x0 τ).app W a)) (m0 ((galAct x0 τ).app W a)) =
      galRep Λ F x0 τ (galRep Λ F x0 (sg a) (m0 a))
    rw [hm0eq]
    have h1 : (galAct x0 (sg ((galAct x0 τ).app W a))).app W (rep a) = (galAct x0 τ).app W a := by
      rw [← hrep_eq τ a]; exact hsg _
    have h2 : (galAct x0 τ).app W a = (galAct x0 (τ * sg a)).app W (rep a) := by rw [galAct_mul, hsg a]
    have hst : (galAct x0 ((τ * sg a)⁻¹ * sg ((galAct x0 τ).app W a))).app W (rep a) = rep a := by
      rw [galAct_mul, h1, h2, ← galAct_mul, inv_mul_cancel, galAct_one]
    have hfix := hm0fix a _ hst
    calc galRep Λ F x0 (sg ((galAct x0 τ).app W a)) (m0 a)
        = galRep Λ F x0 (τ * sg a) (galRep Λ F x0 ((τ * sg a)⁻¹ * sg ((galAct x0 τ).app W a)) (m0 a)) := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      _ = galRep Λ F x0 τ (galRep Λ F x0 (sg a) (m0 a)) := by
          rw [hfix, map_mul, Module.End.mul_apply]
  refine ⟨((inv (descUnit x0 Λ F)).hom.app (op W)).hom ⟨β, hβ⟩, ?_⟩
  apply app_injective_of_isIso (descUnit x0 Λ G) W
  have hn := congrArg (fun t => (t.hom.app (op W)).hom (((inv (descUnit x0 Λ F)).hom.app (op W)).hom ⟨β, hβ⟩))
    (descUnit_natural x0 Λ p)
  refine hn.trans ?_
  refine Subtype.ext (funext fun a => ?_)
  show (((geomPtAt x0).stalkF Λ).map p).hom
      ((((descUnit x0 Λ F).hom.app (op W)).hom (((inv (descUnit x0 Λ F)).hom.app (op W)).hom ⟨β, hβ⟩)).1 a) =
    ((geomPtAt x0).point.toPresheafFiber W a G.obj).hom q
  have e2 : (((descUnit x0 Λ F).hom.app (op W)).hom
      (((inv (descUnit x0 Λ F)).hom.app (op W)).hom ⟨β, hβ⟩)).1 a = β a :=
    congrArg (fun z => z.1 a) (inv_app_apply (descUnit x0 Λ F) W ⟨β, hβ⟩)
  refine (congrArg (((geomPtAt x0).stalkF Λ).map p).hom e2).trans ?_
  show (((geomPtAt x0).stalkF Λ).map p).hom (galRep Λ F x0 (sg a) (m0 a)) = _
  have hnat := LinearMap.congr_fun (galRep_natural Λ p x0 (sg a)) (m0 a)
  simp only [LinearMap.comp_apply] at hnat
  rw [hnat, hm0, ← galRep_germ, hsg a]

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

variable (A)

section Sheaves

variable {Λ : Type} [CommRing Λ]
  {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} (ι : Ns ⟶ I) (p : I ⟶ Q)

variable {A ι p}

/-- **Local triviality (LT)**: a section of `Q` over `g^* Spec B` satisfying the Kummer condition for units of `B`
lifts to `I` on an étale surjective `V' ⟶ Spec B`. -/
theorem exists_lift (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (k : ℕ) :
    ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B]
      (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) (u : Fin k → Bˣ) (e : Fin k → stalk Λ Ns (x0 A)),
      KC A ι p hζ B q u e →
      ∃ (V' : (Spec (CommRingCat.of A)).Etale) (F : V' ⟶ specEt A B), (∀ v : (specEt A B).left, ∃ v', F.left v' = v) ∧
        ∃ f : I.obj.obj (op ((etPull (gen A)).obj V')),
          (p.hom.app _).hom f = (Q.obj.map ((etPull (gen A)).map F).op).hom q := by
  induction k with
  | zero =>
    intro B _ _ _ q u e hkc
    obtain ⟨f, hf⟩ := GalLift.exists_lift_of_fixed (x0 A) p _ q (fun a => by
      obtain ⟨m, hm, β, -, hobs⟩ := hkc a
      refine ⟨m, fun σ hσ => Obs.fix_of_obs_eq_zero (adm hex q a m hm σ hσ) ?_, hm⟩
      rw [hobs σ hσ]
      exact Finset.sum_empty)
    refine ⟨specEt A B, 𝟙 _, fun v => ⟨v, rfl⟩, f, ?_⟩
    rw [hf, CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  | succ k ih =>
    intro B _ _ _ q u e hkc
    have hdB : IsUnit (d : B) := by simpa using hdA.map (algebraMap A B)
    let B₁ := AdjoinRoot (KumEt.kumPoly d (u 0 : B))
    have : Algebra.Etale B B₁ := KumEt.etale_kum (NeZero.ne d) hdB (u 0).isUnit
    have : Algebra.Etale A B₁ := Algebra.Etale.comp A B B₁
    let h : B →ₐ[A] B₁ := IsScalarTower.toAlgHom A B B₁
    let q₁ := (Q.obj.map ((etPull (gen A)).map (specEtMap h)).op).hom q
    let u₁ : Fin k → B₁ˣ := fun i => Units.map (algebraMap B B₁ : B →* B₁) (u i.succ)
    have hkc₁ : KC A ι p hζ B₁ q₁ u₁ (fun i => e i.succ) := by
      intro a'
      obtain ⟨m, hm, β, hβ, hobs⟩ := hkc (fmap A h a')
      refine ⟨m, ?_, fun i => β i.succ, fun i => ?_, fun σ hσ => ?_⟩
      · have hw := congrArg (fun φ => φ.hom q) (GrothendieckTopology.Point.toPresheafFiber_w
          (Φ := (geomPtAt (x0 A)).point) ((etPull (gen A)).map (specEtMap h)) a' Q.obj)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
        exact hm.trans hw.symm
      · rw [hβ i.succ]
        exact (phiB_map A h a' (u i.succ : B)).symm
      · have hσ' : (galAct (x0 A) σ).app _ (fmap A h a') = fmap A h a' := by
          rw [galAct_fmap, hσ]
        rw [hobs σ hσ', Fin.sum_univ_succ]
        have h0 : dlog hζ (σ (β 0) / β 0) = 0 := by
          let r := phiB A a' (AdjoinRoot.root (KumEt.kumPoly d (u 0 : B)))
          have hr : r ^ d = β 0 ^ d := by
            rw [hβ 0, ← map_pow, KumEt.root_pow_kum]
            exact phiB_map A h a' (u 0 : B)
          have hβ0 : β 0 ≠ 0 := by
            intro h0
            have := hβ 0
            rw [h0, zero_pow (NeZero.ne d)] at this
            exact ((u 0).isUnit.map (phiB A (fmap A h a'))).ne_zero this.symm
          have hr0 : r ≠ 0 := by
            intro h0
            rw [h0, zero_pow (NeZero.ne d)] at hr
            exact hβ0 (pow_eq_zero_iff (NeZero.ne d) |>.mp hr.symm)
          have hσr : σ r = r := by
            have := FibPt.phi_galAct_apply (x0 A) (gen A) (specEt A B₁) (𝟙 _) σ a'
              (AdjoinRoot.root (KumEt.kumPoly d (u 0 : B)))
            rw [hσ] at this
            exact this.symm
          have h1 : (β 0 / r) ^ d = 1 := by rw [div_pow, ← hr, div_self (pow_ne_zero _ hr0)]
          obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
          have hb : β 0 = ζ ^ i * r := by rw [hi, div_mul_cancel₀ _ hr0]
          have hσb : σ (β 0) = β 0 := by rw [hb, map_mul, map_pow, hζG, hσr]
          rw [hσb, div_self hβ0]
          have := dlog_epow hζ (0 : ZMod d)
          rwa [epow, ZMod.val_zero, pow_zero] at this
        rw [h0, ZMod.val_zero, zero_smul, zero_add]
    obtain ⟨V', F, hF, f, hf⟩ := ih B₁ q₁ u₁ (fun i => e i.succ) hkc₁
    refine ⟨V', F ≫ specEtMap h, fun v => ?_, f, ?_⟩
    · obtain ⟨v₁, hv₁⟩ := KumEt.comap_surjective_kum (NeZero.ne d) (u 0 : B) v
      obtain ⟨v', hv'⟩ := hF v₁
      refine ⟨v', ?_⟩
      show (specEtMap h).left (F.left v') = v
      rw [hv']
      exact hv₁
    · rw [hf]
      simp only [q₁, CategoryTheory.Functor.map_comp, op_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

end Sheaves

end RamanujanPetersson.EtCompact.LT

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

variable {Λ : Type} [CommRing Λ]

/-- **`Λ_U ⟶ g_*Λ_η` is an isomorphism** on `U = Spec A`. -/
theorem isIso_uC_genPt : IsIso (uC (Λ := Λ) (gη A) (ModuleCat.of Λ Λ)) :=
  isIso_uC _ _ (hne_gη A) (hloc_gη A)

end Spec

end SgUnit

end RamanujanPetersson.EtCompact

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

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

section Full

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {Λ : Type} [CommRing Λ]

/-- **Lisse sheaves on `Spec A` with equivariantly isomorphic generic stalks are isomorphic.** -/
theorem nonempty_iso_of_stalk {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (σ : Gal (genPt A)) (v : stalk Λ F (genPt A)),
      e.hom.hom (galRep Λ F (genPt A) σ v) = galRep Λ G (genPt A) σ (e.hom.hom v)) :
    Nonempty (F ≅ G) := by
  have hinv : ∀ (σ : Gal (genPt A)) (w : stalk Λ G (genPt A)),
      e.inv.hom (galRep Λ G (genPt A) σ w) = galRep Λ F (genPt A) σ (e.inv.hom w) := by
    intro σ w
    have h := he σ (e.inv.hom w)
    rw [iso_inv_hom_apply] at h
    rw [← h, iso_hom_inv_apply]
  obtain ⟨φ, hφ⟩ := full A hG e.hom.hom he
  obtain ⟨ψ, hψ⟩ := full A hF e.inv.hom hinv
  let s := geomPtAt (genPt A)
  have h1 : φ ≫ ψ = 𝟙 F := stalk_faithful hF hF.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    show ((s.stalkF Λ).map ψ).hom (((s.stalkF Λ).map φ).hom v) = v
    rw [hφ, hψ]
    exact iso_hom_inv_apply Λ e v)
  have h2 : ψ ≫ φ = 𝟙 G := stalk_faithful hG hG.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    show ((s.stalkF Λ).map φ).hom (((s.stalkF Λ).map ψ).hom w) = w
    rw [hφ, hψ]
    exact iso_inv_hom_apply Λ e w)
  exact ⟨⟨φ, ψ, h1, h2⟩⟩

end Full

section Rep

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- `galRep` as a hom to units, killed by `ker genToPi1` (`galRep_unram`). -/
def fibRepU (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F) :
    {g : Gal (genPt A) →* (Module.End Λ (stalk Λ F (genPt A)))ˣ // (genToPi1 A K).ker ≤ g.ker} :=
  ⟨(galRep Λ F (genPt A)).toHomUnits, fun σ hσ => MonoidHom.mem_ker.2 (Units.ext
    ((UnramMain.galRep_unram A K F hF σ (MonoidHom.mem_ker.1 hσ)).trans rfl))⟩

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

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

/-- **The Cech complex of a surjective etale arrow with values in the god sheaf is exact in degrees `≥ 1`.** -/
theorem god_cech_exactAt' {V W : Y.Etale} (f : V ⟶ W) (hf : Function.Surjective f.left) (n : ℕ) :
    ((alternatingCofaceMapComplex (ModuleCat.{u} Λ)).obj
      ((Arrow.mk f).cechNerve.rightOp ⋙ (god Λ F).obj)).ExactAt (n + 1) :=
  god_cech_exactAt f (fun x : Y => (geomPtAt x).point) (godJ Λ F) (cover_of_surjective f hf) n

end RamanujanPetersson.EtCompact.Cech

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

end EqMap

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]

variable (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W) (f : V →ₗ[Λ] W)
  (hf : ∀ g : C.G, f ∘ₗ ρV g = ρW g ∘ₗ f)

/-- **The stalk map of `FVMap f` is `f`** (at `t ≫ π`, inverse form). -/
theorem stalkFV_FVMap (t : GeomPt (SY C)) (v : V) :
    (((t.map (pr C)).stalkF Λ).map (FVMap Λ ρV ρW f hf)).hom ((stalkFV Λ ρV t).inv.hom v) =
      (stalkFV Λ ρW t).inv.hom (f v) := by
  rw [stalkFV_inv, stalkFV_inv, ← FVMap_unitFV Λ ρV ρW f hf v]
  have h := congrArg (fun φ => φ.hom (unitFV Λ ρV v))
    ((t.map (pr C)).point.toPresheafFiber_naturality (FVMap Λ ρV ρW f hf).hom (tx (etId (SY C)))
      (liftX (pr C) t t.top))
  first
  | exact h
  | exact h.symm

end TorSec

end RamanujanPetersson.EtSheaves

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

end Rep

section Point

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- **Cocycles in an injective sheaf are coboundaries** (on a point). -/
theorem coboundary_of_injective (I : EtSh Λ X) [Injective I] {b : Gal x0 → stalk Λ I x0}
    (hb : IsCocycle (galRep Λ I x0) b) (hbl : IsLocallyConstant b) :
    ∃ m₀ : stalk Λ I x0, ∀ g, b g = galRep Λ I x0 g m₀ - m₀ := by
  set ρ := galRep Λ I x0 with hρdef
  have hρE : ∀ v : stalk Λ I x0 × Λ, ∃ H : Subgroup (Gal x0), IsOpen (H : Set (Gal x0)) ∧
      ∀ σ ∈ H, extRep ρ b hb σ v = v := by
    intro v
    obtain ⟨H, hH, hv⟩ := exists_open_fix Λ I x0 v.1
    refine ⟨repStab (extRep ρ b hb) v, Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      (Filter.inter_mem (hH.mem_nhds H.one_mem)
        ((hbl.isOpen_fiber 0).mem_nhds (show b 1 ∈ ({0} : Set (stalk Λ I x0)) from hb.map_one))) ?_),
      fun σ hσ => hσ⟩
    rintro σ ⟨hσH, hσ0⟩
    show extRep ρ b hb σ v = v
    rw [extRep_apply, hv σ hσH, show b σ = 0 from hσ0, smul_zero, add_zero]
  obtain ⟨E, e, he⟩ := specField_essSurj x0 Λ (extRep ρ b hb) hρE
  have heq : ∀ (σ : Gal x0) (w : stalk Λ I x0 × Λ),
      galRep Λ E x0 σ (e.symm w) = e.symm (extRep ρ b hb σ w) := by
    intro σ w
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let jl : stalk Λ I x0 →ₗ[Λ] stalk Λ E x0 := e.symm.toLinearMap ∘ₗ LinearMap.inl Λ _ Λ
  have hjl : ∀ σ : Gal x0, jl ∘ₗ galRep Λ I x0 σ = galRep Λ E x0 σ ∘ₗ jl := by
    intro σ
    refine LinearMap.ext fun m => ?_
    show e.symm (LinearMap.inl Λ _ Λ (ρ σ m)) = galRep Λ E x0 σ (e.symm (LinearMap.inl Λ _ Λ m))
    rw [heq, extRep_inl]
  let j : I ⟶ E := (specField_homEquiv x0 Λ I E).symm ⟨jl, hjl⟩
  have hj : (((geomPtAt x0).stalkF Λ).map j).hom = jl :=
    congrArg Subtype.val ((specField_homEquiv x0 Λ I E).apply_symm_apply ⟨jl, hjl⟩)
  have hmono : Mono j := by
    rw [mono_iff_stalk Λ j]
    intro x
    have := subsingleton_of_isIso x0
    rw [Subsingleton.elim x x0, ModuleCat.mono_iff_injective]
    show Function.Injective (((geomPtAt x0).stalkF Λ).map j).hom
    rw [hj, LinearMap.coe_comp]
    exact e.symm.injective.comp LinearMap.inl_injective
  let r : E ⟶ I := Injective.factorThru (𝟙 I) j
  have hjr : j ≫ r = 𝟙 I := Injective.comp_factorThru (𝟙 I) j
  let rl : stalk Λ I x0 × Λ →ₗ[Λ] stalk Λ I x0 := (((geomPtAt x0).stalkF Λ).map r).hom ∘ₗ e.symm.toLinearMap
  have h1 : rl ∘ₗ LinearMap.inl Λ _ Λ = LinearMap.id :=
    calc rl ∘ₗ LinearMap.inl Λ _ Λ = (((geomPtAt x0).stalkF Λ).map r).hom ∘ₗ jl := rfl
      _ = (((geomPtAt x0).stalkF Λ).map (j ≫ r)).hom := by
        rw [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, hj]
      _ = LinearMap.id := by rw [hjr, CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  have h2 : ∀ σ : Gal x0, rl ∘ₗ extRep ρ b hb σ = ρ σ ∘ₗ rl := by
    intro σ
    refine LinearMap.ext fun w => ?_
    show (((geomPtAt x0).stalkF Λ).map r).hom (e.symm (extRep ρ b hb σ w)) =
      ρ σ ((((geomPtAt x0).stalkF Λ).map r).hom (e.symm w))
    rw [← heq]
    exact LinearMap.congr_fun (galRep_natural Λ r x0 σ) (e.symm w)
  exact (exists_retraction_iff ρ hb).1 ⟨rl, h1, h2⟩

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

end LerayG

open RamanujanPetersson.EtSheaves

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (Λ : Type u) [CommRing Λ]

variable {g Λ}

/-- **`H^(n+3)(X, g_* N) = 0`** when `H^(n+1)(X, R¹g_* N) = 0` (and `H²(Y, -) = 0`, `R²g_* = 0`). -/
theorem H_push_eq_zero_of_R1 (hη : ∀ (M : EtSh Λ Y) (e : H Λ M 2), e = 0)
    (hR : ∀ M : EtSh Λ Y, IsZero (R1 g Λ (Qt Λ M))) (n : ℕ) (N : EtSh Λ Y)
    (h1 : ∀ e : H Λ (R1 g Λ N) (n + 1), e = 0) (e : H Λ ((push g Λ).obj N) (n + 3)) : e = 0 := by
  have := LerayG.pzm (pullAdj g Λ)
  exact LerayG.H_push_eq_zero_of_R1 (pullAdj g Λ) (pullConst Λ g (ModuleCat.of Λ Λ)) hη hR n N h1 e

end RamanujanPetersson.EtCompact

end

end


