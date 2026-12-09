-- Prove2me | Definitions.hex_a7.hex_84.Def_RPLib_FX_EtArtinVan_016
-- name    : RPLib_FX_EtArtinVan_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:07:27.705419+00:00
-- url     : https://prove2.me/theorems/a784e906-ebe1-55f7-9f12-06b3c84c8101
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 016
-- statement:
--   File 016 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_FVRes`: S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse
--   * `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
--   * `S4.Def_RP_EtSheaves_SpecEq`: S4-EtSheaves, part 30: Galois descent over a field
--   * `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
--   * `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
--   * `S4.Def_RP_EtSheaves_GenUniq`: S4-EtSheaves, O10f part b: sections of a locally constant sheaf are determined by their generic germs
--   * `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtCompact_KCe`: S4-EtCompact, part 53: the Kummer condition for elements (F7b of plan v5)
--   * `S4.Def_RP_EtSheaves_SpecEs`: S4-EtSheaves, part 32: every discrete Galois module is the stalk of a sheaf over a field
--   * `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
--   * `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
--   * `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--   * `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
--   * `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
--   * `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
--   * `S4.Def_RP_EtCompact_KDecAt`: S4-EtCompact, part 58: Kummer decomposition of the obstruction at a fibre point (F7e3 of plan v5)
--   * `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_f8.hex_07.Def_RPLib_FX_EtArtinVan_013
import Definitions.hex_8a.hex_b5.Def_RPLib_FX_EtArtinVan_014
import Definitions.hex_c5.hex_39.Def_RPLib_FX_EtArtinVan_015

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 016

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
* `S4.Def_RP_EtSheaves_SpecEq`: S4-EtSheaves, part 30: Galois descent over a field
* `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
* `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
* `S4.Def_RP_EtSheaves_GenUniq`: S4-EtSheaves, O10f part b: sections of a locally constant sheaf are determined by their generic germs
* `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtCompact_KCe`: S4-EtCompact, part 53: the Kummer condition for elements (F7b of plan v5)
* `S4.Def_RP_EtSheaves_SpecEs`: S4-EtSheaves, part 32: every discrete Galois module is the stalk of a sheaf over a field
* `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
* `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
* `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
* `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
* `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
* `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
* `S4.Def_RP_EtCompact_KDecAt`: S4-EtCompact, part 58: Kummer decomposition of the obstruction at a fibre point (F7e3 of plan v5)
* `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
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

theorem eT_naturality {T' T : (SY C).Etale} (h : T' ⟶ T) (s : (FV C Λ ρ).obj.obj (op (tx T))) :
    eT Λ ρ T' (((FV C Λ ρ).obj.map ((etComp (pr C)).map h).op).hom s) =
      ((VX A Λ V).obj.map ((etComp (pr C)).map h).op).hom (eT Λ ρ T s) := by
  let s1 : (VX A Λ V).obj.obj (op (tp T)) := s.1
  change ((VX A Λ V).obj.map (sec T' 1).op).hom (((VX A Λ V).obj.map
      ((etComp (pr C)).map ((etPull (pr C)).map ((etComp (pr C)).map h))).op).hom s1) =
    ((VX A Λ V).obj.map ((etComp (pr C)).map h).op).hom (((VX A Λ V).obj.map (sec T 1).op).hom s1)
  exact (map_map_apply (VX A Λ V) _ (sec T' 1) s1).trans
    ((congrArg (fun g => ((VX A Λ V).obj.map g.op).hom s1) (sec_naturality h 1)).trans
      (map_map_apply (VX A Λ V) (sec T 1) ((etComp (pr C)).map h) s1).symm)

/-- **`F_V|_Y ≅ V_X|_Y`.** -/
def resIso : (res (pr C) Λ).obj (FV C Λ ρ) ≅ (res (pr C) Λ).obj (VX A Λ V) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun T => (eT Λ ρ T.unop).toModuleIso) (by
      intro T T' h
      ext s
      exact eT_naturality Λ ρ h.unop s))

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

theorem resIso_inv_app (T : (SY C).Etale) (z : (VX A Λ V).obj.obj (op (tx T))) :
    ((resIso Λ ρ).inv.hom.app (op T)).hom z = (eT Λ ρ T).symm z := rfl

theorem eT_map_actE (g : C.G) (s : (FV C Λ ρ).obj.obj (op (tx (etId (SY C))))) :
    eT Λ ρ (etId (SY C)) (((FV C Λ ρ).obj.map (actE g).op).hom s) =
      ((VX A Λ V).obj.map (actE g).op).hom
        (((th C Λ ρ g⁻¹).hom.app (op (tx (etId (SY C))))).hom (eT Λ ρ (etId (SY C)) s)) := by
  let s1 : (VX A Λ V).obj.obj (op (tp (etId (SY C)))) := s.1
  have hm : ((VX A Λ V).obj.map (sec (etId (SY C)) g⁻¹).op).hom s1 =
      ((th C Λ ρ g⁻¹).hom.app (op (tx (etId (SY C))))).hom
        (((VX A Λ V).obj.map (sec (etId (SY C)) 1).op).hom s1) := by
    have h := (mem_FV_iff Λ ρ (etId (SY C)) s1).1 s.2 g⁻¹ 1
    rwa [one_mul] at h
  change ((VX A Λ V).obj.map (sec (etId (SY C)) 1).op).hom (((VX A Λ V).obj.map
      ((etComp (pr C)).map ((etPull (pr C)).map (actE g))).op).hom s1) =
    ((VX A Λ V).obj.map (actE g).op).hom (((th C Λ ρ g⁻¹).hom.app (op (tx (etId (SY C))))).hom
      (((VX A Λ V).obj.map (sec (etId (SY C)) 1).op).hom s1))
  exact (map_map_apply (VX A Λ V) ((etComp (pr C)).map ((etPull (pr C)).map (actE g))) (sec (etId (SY C)) 1) s1).trans
    ((congrArg (fun f => ((VX A Λ V).obj.map f.op).hom s1) (sec_actE g)).trans
      ((map_map_apply (VX A Λ V) (sec (etId (SY C)) g⁻¹) (actE g) s1).symm.trans
        (congrArg ((VX A Λ V).obj.map (actE g).op).hom hm)))

/-- **`g` moves `unitFV v` to `unitFV (ρ g v)`.** -/
theorem map_actE_unitFV (g : C.G) (v : V) :
    ((FV C Λ ρ).obj.map (actE g).op).hom (unitFV Λ ρ v) = unitFV Λ ρ (ρ g v) := by
  refine (eT Λ ρ (etId (SY C))).injective ((eT_map_actE Λ ρ g _).trans ?_)
  rw [unitFV, unitFV, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, th_constUnit, inv_inv,
    map_constUnit]

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_SpecEq =====
section

/-!
# S4-EtSheaves, part 30: Galois descent over a field

For `X` with `X.fromSpecResidueField x0` an isomorphism, evaluation `evG` on the stalk of the sheaf of
`Gal(Ω/κ(x0))`-equivariant maps is injective (`evG_injective`: an equivariant map vanishing at one point of a
residue-field neighbourhood vanishes on its whole, transitive, fibre). Hence the descent unit
`descUnit F : F ⟶ skyG(F_x̄)` (a section goes to its germs) is an isomorphism (`isIso_descUnit`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] (Λ : Type u) [CommRing Λ]

section Ev

end Ev

variable (F : EtSh Λ X)

/-- **Galois descent over a field**: `F ≅ skyG(F_x̄)`. -/
theorem isIso_descUnit : IsIso (descUnit x0 Λ F) := by
  haveI := subsingleton_of_isIso x0
  rw [isIso_iff_stalk Λ]
  intro x
  rw [Subsingleton.elim x x0]
  have hinj := evG_injective x0 Λ (fun σ => galRep Λ F x0 σ)
  have hl := unitG_evG_apply (geomPtAt x0).point (galAct x0) Λ F (fun σ => galRep Λ F x0 σ)
    (galRep_germ Λ F x0)
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨Function.LeftInverse.injective hl, fun w => ⟨_, hinj (hl _)⟩⟩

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

end Map

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] (Λ : Type u) [CommRing Λ]

instance isIso_descUnit' (F : EtSh Λ X) : IsIso (descUnit x0 Λ F) := isIso_descUnit x0 Λ F

/-- On stalks, the inverse of the descent unit is evaluation. -/
theorem inv_descUnit_apply (F : EtSh Λ X)
    (w : ((geomPtAt x0).stalkF Λ).obj (skyG (geomPtAt x0).point (galAct x0) Λ (fun σ => galRep Λ F x0 σ))) :
    (((geomPtAt x0).stalkF Λ).map (inv (descUnit x0 Λ F))).hom w =
      (evG (geomPtAt x0).point (galAct x0) Λ (fun σ => galRep Λ F x0 σ)).hom w := by
  have e : ((geomPtAt x0).stalkF Λ).map (inv (descUnit x0 Λ F)) ≫
      ((geomPtAt x0).stalkF Λ).map (descUnit x0 Λ F) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  have h1 : (((geomPtAt x0).stalkF Λ).map (descUnit x0 Λ F)).hom
      ((((geomPtAt x0).stalkF Λ).map (inv (descUnit x0 Λ F))).hom w) = w :=
    congrArg (fun g => g.hom w) e
  have hl := descUnit_evG x0 Λ F ((((geomPtAt x0).stalkF Λ).map (inv (descUnit x0 Λ F))).hom w)
  rw [h1] at hl
  exact hl.symm

/-- **Naturality of the descent unit**: `φ ≫ descUnit G = descUnit F ≫ skyMap φ_x̄`. -/
theorem descUnit_natural {F G : EtSh Λ X} (φ : F ⟶ G) :
    φ ≫ descUnit x0 Λ G = descUnit x0 Λ F ≫ skyMap (geomPtAt x0).point (galAct x0) Λ
      (fun σ => galRep Λ F x0 σ) (fun σ => galRep Λ G x0 σ) (((geomPtAt x0).stalkF Λ).map φ).hom
      (galRep_natural Λ φ x0) := by
  have := subsingleton_of_isIso x0
  refine hom_ext_stalk Λ fun x => ?_
  rw [Subsingleton.elim x x0, Functor.map_comp, Functor.map_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  have hinj := evG_injective x0 Λ (fun σ => galRep Λ G x0 σ)
  apply hinj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [descUnit_evG]
  refine Eq.trans ?_ (skyMap_evG_apply (geomPtAt x0).point (galAct x0) Λ _ _ _ _ _).symm
  exact congrArg _ (descUnit_evG x0 Λ F v).symm

end RamanujanPetersson.EtSheaves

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

/-- Germs of `q` at points of a stabiliser are fixed: the obstruction is defined there. -/
theorem adm (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    {W : (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))).Etale} (q : Q.obj.obj (op W))
    (a : (geomPtAt (x0 A)).point.fiber.obj W) (m : stalk Λ I (x0 A))
    (hm : (((geomPtAt (x0 A)).stalkF Λ).map p).hom m = ((geomPtAt (x0 A)).point.toPresheafFiber _ a Q.obj).hom q)
    (σ : Gal (x0 A)) (hσ : (galAct (x0 A) σ).app _ a = a) :
    ∃ n, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom n = galRep Λ I (x0 A) σ m - m := by
  refine Obs.adm_of hex ?_
  have h1 := LinearMap.congr_fun (galRep_natural Λ p (x0 A) σ) m
  simp only [LinearMap.comp_apply] at h1
  rw [h1, hm, ← galRep_germ, hσ]

end Sheaves

end RamanujanPetersson.EtCompact.LT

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

/-- **Generic germs determine sections** of a locally constant sheaf. -/
theorem eq_of_germ (hgen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O) {G : EtSh Λ X}
    (hG : IsLocConst Λ G) (W : X.Etale) (y₁ y₂ : G.obj.obj (op W))
    (h : ∀ a : (geomPtAt x0).point.fiber.obj W, ((geomPtAt x0).point.toPresheafFiber W a G.obj).hom y₁ =
      ((geomPtAt x0).point.toPresheafFiber W a G.obj).hom y₂) :
    y₁ = y₂ :=
  sub_eq_zero.1 (eq_zero_of_germ x0 hgen hG W (y₁ - y₂) fun a => by rw [map_sub, h a, sub_self])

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

theorem good_unique (H : Hyp x0 f) (U : X.Etale) {z : F.obj.obj (op U)} {y₁ y₂ : G.obj.obj (op U)}
    (h₁ : Good x0 f U z y₁) (h₂ : Good x0 f U z y₂) : y₁ = y₂ :=
  GenUniq.eq_of_germ x0 H.gen H.locConst U y₁ y₂ fun a => (h₁ a).trans (h₂ a).symm

/-- **Good sections exist** on every etale `U`: glue the local ones from the charts. -/
theorem exists_good (H : Hyp x0 f) (U : X.Etale) (z : F.obj.obj (op U)) : ∃ y, Good x0 f U z y := by
  let R : Sieve U :=
    { arrows := fun _ g => ∃ y, Good x0 f _ ((F.obj.map g.op).hom z) y
      downward_closed := fun {V W} {g} (hg : ∃ y, Good x0 f V ((F.obj.map g.op).hom z) y) k => by
        obtain ⟨y, hy⟩ := hg
        refine ⟨(G.obj.map k.op).hom y, fun a => ((good_map x0 f k hy) a).trans ?_⟩
        exact congrArg (fun s => f (((geomPtAt x0).point.toPresheafFiber W a F.obj).hom s))
          (map_map_apply F g k z) }
  have hR : R ∈ X.smallEtaleTopology U := by
    refine (mem_smallEtale_iff U R).2 fun u => ?_
    obtain ⟨T, h, _, g, w, hw, ⟨M, ⟨e⟩⟩, huniq⟩ := H.chart U u
    exact ⟨_, g, w, LocalEx.exists_good x0 f H.equiv h M e huniq _, hw⟩
  obtain ⟨s, hs, -⟩ := existsUnique_glueS G R hR (fun _ _ hg => Classical.choose hg) (by
    intro V₁ V₂ W g₁ g₂ h₁ h₂ k₁ k₂ hk
    refine GenUniq.eq_of_germ x0 H.gen H.locConst W _ _ fun a => ?_
    refine ((germ_map x0 G k₁ a _).trans (Classical.choose_spec h₁ _)).trans
      (Eq.trans ?_ ((germ_map x0 G k₂ a _).trans (Classical.choose_spec h₂ _)).symm)
    refine congrArg f ((germ_map x0 F g₁ _ z).trans (Eq.trans ?_ (germ_map x0 F g₂ _ z).symm))
    have e : (geomPtAt x0).point.fiber.map g₁ ((geomPtAt x0).point.fiber.map k₁ a) =
        (geomPtAt x0).point.fiber.map g₂ ((geomPtAt x0).point.fiber.map k₂ a) :=
      (Functor.map_comp_apply (geomPtAt x0).point.fiber k₁ g₁ a).symm.trans
        ((congrArg (fun m => (geomPtAt x0).point.fiber.map m a) hk).trans (Functor.map_comp_apply (geomPtAt x0).point.fiber k₂ g₂ a))
    exact congrArg (fun b => ((geomPtAt x0).point.toPresheafFiber U b F.obj).hom z) e)
  refine ⟨s, fun a => ?_⟩
  obtain ⟨V, g, hg, b, rfl⟩ := (geomPtAt x0).point.jointly_surjective R hR a
  exact (germ_map x0 G g b s).symm.trans
    ((congrArg ((geomPtAt x0).point.toPresheafFiber V b G.obj).hom (hs g hg)).trans
      ((Classical.choose_spec hg b).trans (congrArg f (germ_map x0 F g b z))))

/-- The glued map on sections over `U`. -/
def phiFun (H : Hyp x0 f) (U : X.Etale) (z : F.obj.obj (op U)) : G.obj.obj (op U) :=
  Classical.choose (exists_good x0 f H U z)

theorem phiFun_good (H : Hyp x0 f) (U : X.Etale) (z : F.obj.obj (op U)) : Good x0 f U z (phiFun x0 f H U z) :=
  Classical.choose_spec (exists_good x0 f H U z)

theorem phiFun_map (H : Hyp x0 f) {U V : X.Etale} (g : V ⟶ U) (z : F.obj.obj (op U)) :
    phiFun x0 f H V ((F.obj.map g.op).hom z) = (G.obj.map g.op).hom (phiFun x0 f H U z) :=
  good_unique x0 f H V (phiFun_good x0 f H V _) (good_map x0 f g (phiFun_good x0 f H U z))

/-- `phiFun` is linear. -/
def phiLin (H : Hyp x0 f) (U : X.Etale) : F.obj.obj (op U) →ₗ[Λ] G.obj.obj (op U) where
  toFun := phiFun x0 f H U
  map_add' z₁ z₂ := good_unique x0 f H U (phiFun_good x0 f H U (z₁ + z₂)) fun a =>
    (map_add _ _ _).trans ((congrArg₂ (· + ·) (phiFun_good x0 f H U z₁ a) (phiFun_good x0 f H U z₂ a)).trans
      ((map_add f _ _).symm.trans (congrArg f (map_add _ _ _).symm)))
  map_smul' c z := good_unique x0 f H U (phiFun_good x0 f H U (c • z)) fun a =>
    (map_smul _ c _).trans ((congrArg (c • ·) (phiFun_good x0 f H U z a)).trans
      ((map_smul f c _).symm.trans (congrArg f (map_smul _ c z).symm)))

/-- The sheaf map glued from good sections. -/
def phi (H : Hyp x0 f) : F ⟶ G :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (phiLin x0 f H U.unop)
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun z => phiFun_map x0 f H g.unop z) }

/-- **The stalk of `φ` at the generic geometric point is `f`.** -/
theorem stalk_phi (H : Hyp x0 f) : (((geomPtAt x0).stalkF Λ).map (phi x0 f H)).hom = f := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨U, a, z, rfl⟩ := (geomPtAt x0).point.toPresheafFiber_jointly_surjective (P := F.obj) v
  have h1 : (((geomPtAt x0).stalkF Λ).map (phi x0 f H)).hom
      (((geomPtAt x0).point.toPresheafFiber U a F.obj).hom z) =
      ((geomPtAt x0).point.toPresheafFiber U a G.obj).hom (phiFun x0 f H U z) :=
    congrArg (fun φ => φ.hom z) (GrothendieckTopology.Point.toPresheafFiber_naturality
      (Φ := (geomPtAt x0).point) (phi x0 f H).hom U a)
  exact h1.trans (phiFun_good x0 f H U z a)

/-- **Fullness of the generic fibre functor** (abstract form): under `Hyp`, every Galois-equivariant map of generic
stalks `F_x̄₀ → G_x̄₀` is the stalk of a sheaf map `F ⟶ G`. -/
theorem full (H : Hyp x0 f) : ∃ φ : F ⟶ G, (((geomPtAt x0).stalkF Λ).map φ).hom = f :=
  ⟨phi x0 f H, stalk_phi x0 f H⟩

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

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

theorem hloc_gη (V : (Spec (CommRingCat.of A)).Etale) (v : V.left) :
    ∃ (V' : (Spec (CommRingCat.of A)).Etale) (f : V' ⟶ V) (v' : V'.left),
      f.left v' = v ∧ ∀ a b : ((etPull (gη A)).obj V').left, a = b := by
  obtain ⟨T, h, hh, c, w, hw, -, huniq⟩ := ChartSch.hChart A (unitSh ℤ _) isLisse_unitSh V v
  have h1 : ∀ z : T, ((etComp h).obj (etId T)).hom z = h z := fun z => by
    show (𝟙 T ≫ h) z = h z
    rw [Category.id_comp]
  refine ⟨(etComp h).obj (etId T), c, w, hw, fun a b => fst_injective (GenBr.genPt A)
    ((etComp h).obj (etId T)).hom (huniq _ _ ((h1 _).symm.trans (fst_over _ _ a))
      ((h1 _).symm.trans (fst_over _ _ b)))⟩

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

/-- **Fullness of the generic fibre functor on `Spec A`.** -/
theorem full {F G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    (f : stalk Λ F (genPt A) →ₗ[Λ] stalk Λ G (genPt A))
    (hf : ∀ (σ : Gal (genPt A)) (v : stalk Λ F (genPt A)),
      f (galRep Λ F (genPt A) σ v) = galRep Λ G (genPt A) σ (f v)) :
    ∃ φ : F ⟶ G, (((geomPtAt (genPt A)).stalkF Λ).map φ).hom = f :=
  FullAbs.full (genPt A) f ⟨genPt_mem A, hG.isLocConst, ChartSch.hChart A G hG, hf⟩

end Full

section Rep

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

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

end ObsSub

variable (A : Type) [CommRing A] [IsDomain A]

section Sheaves

variable {Λ : Type} [CommRing Λ]
  {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} (ι : Ns ⟶ I) (p : I ⟶ Q)

variable {A ι p}

/-- **One point suffices** over a one-point `g^* Spec B`. -/
theorem kc_of_one (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hι : Function.Injective (((geomPtAt (x0 A)).stalkF Λ).map ι).hom)
    (hN : ∀ (σ : Gal (x0 A)) (n : stalk Λ Ns (x0 A)),
      galRep Λ I (x0 A) σ ((((geomPtAt (x0 A)).stalkF Λ).map ι).hom n) = (((geomPtAt (x0 A)).stalkF Λ).map ι).hom n)
    {d : ℕ} [NeZero d] {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    [Subsingleton ((etPull (gen A)).obj (specEt A B)).left]
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) {k : ℕ} (u : Fin k → B)
    (e : Fin k → stalk Λ Ns (x0 A)) (a₀ : Fib A B) (h₀ : KCAt A ι p hζ q u e a₀) : KCe A ι p hζ q u e := by
  intro a
  obtain ⟨τ, rfl⟩ := FibPt.exists_galAct_eq (x0 A) a₀ a
  obtain ⟨m, hm, β, hβ, hobs⟩ := h₀
  refine ⟨galRep Λ I (x0 A) τ m, ?_, fun i => τ (β i), fun i => ?_, fun σ hσ => ?_⟩
  · have h1 := LinearMap.congr_fun (galRep_natural Λ p (x0 A) τ) m
    simp only [LinearMap.comp_apply] at h1
    rw [h1, hm, ← galRep_germ]
  · show τ (β i) ^ d = phiB A _ (u i)
    rw [← map_pow, hβ i]
    exact (FibPt.phi_galAct_apply (x0 A) (gen A) (specEt A B) (𝟙 _) τ a₀ (u i)).symm
  · have hσ' : (galAct (x0 A) (τ⁻¹ * σ * τ)).app _ a₀ = a₀ := by
      rw [galAct_mul, galAct_mul, hσ, ← galAct_mul, inv_mul_cancel, galAct_one]
    have hconj := Obs.obs_conj hι hN τ (adm hex q a₀ m hm (τ⁻¹ * σ * τ) hσ')
    have he : τ * (τ⁻¹ * σ * τ) * τ⁻¹ = σ := by group
    rw [he] at hconj
    rw [hconj, hobs _ hσ']
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    have hx : τ ((τ⁻¹ * σ * τ) (β i) / β i) = (τ⁻¹ * σ * τ) (β i) / β i := by
      by_cases hb : β i = 0
      · rw [hb, div_zero, map_zero]
      · have h2 : (τ⁻¹ * σ * τ) (β i) ^ d = β i ^ d := by
          rw [← map_pow, hβ i]
          exact (FibPt.phi_galAct_apply (x0 A) (gen A) (specEt A B) (𝟙 _) (τ⁻¹ * σ * τ) a₀ (u i)).symm.trans
            (congrArg (fun a => phiB A a (u i)) hσ')
        have h1 : ((τ⁻¹ * σ * τ) (β i) / β i) ^ d = 1 := by
          rw [div_pow, h2, div_self (pow_ne_zero _ hb)]
        obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one h1
        rw [← hj, map_pow, hζG]
    have hy : σ (τ (β i)) / τ (β i) = (τ⁻¹ * σ * τ) (β i) / β i := by
      rw [← hx, map_div₀]
      congr 1
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
      congr 1
      group
    rw [hy]

end Sheaves

section Good

end Good

end RamanujanPetersson.EtCompact.KCe

end

end

-- ===== S4.Def_RP_EtSheaves_SpecEs =====
section

/-!
# S4-EtSheaves, part 32: every discrete Galois module is the stalk of a sheaf over a field

For `X` with `X.fromSpecResidueField x0` an isomorphism and a representation `ρ` of `Gal(Ω/κ(x0))` on `M` with open
stabilizers (a discrete Galois module), evaluation on the stalk of the sheaf `skyG(M)` of equivariant maps is
surjective (`evG_surjective`: `m` fixed by the fixing group of a finite subextension `E` gives the equivariant map
`σ·[E ⊆ Ω] ↦ σ m` on the fibre of `Spec E`), hence bijective, and it intertwines the Galois action on the stalk with
`ρ` (`evG_galRep`). Headline: `specField_essSurj`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] (Λ : Type u) [CommRing Λ]
  {M : Type u} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Gal x0) M)

/-- **Sheaves over a field, essential surjectivity**: every discrete `Gal(Ω/κ(x0))`-module is, Galois-equivariantly,
the stalk `F_x̄` of an etale sheaf `F` on `X ≅ Spec κ(x0)`. -/
theorem specField_essSurj
    (hρ : ∀ m : M, ∃ H : Subgroup (Gal x0), IsOpen (H : Set (Gal x0)) ∧ ∀ σ ∈ H, ρ σ m = m) :
    ∃ (F : EtSh Λ X) (e : stalk Λ F x0 ≃ₗ[Λ] M), ∀ (σ : Gal x0) (v : stalk Λ F x0),
      e (galRep Λ F x0 σ v) = ρ σ (e v) := by
  refine ⟨skyG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ),
    LinearEquiv.ofBijective (evG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ)).hom
      ⟨evG_injective x0 Λ (fun σ => ρ σ), evG_surjective x0 Λ ρ hρ⟩, fun σ v => ?_⟩
  exact evG_galRep x0 Λ ρ σ v

end RamanujanPetersson.EtSheaves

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

variable [HasFiniteWidePullbacks C] [LocallySmall.{w} C] (Φ : GrothendieckTopology.Point.{w} J) {Λ : Type w'} [CommRing Λ] (M : ModuleCat.{w} Λ)
  {V W : C} (f : V ⟶ W)

variable {ι : Type w} (Φs : ι → GrothendieckTopology.Point.{w} J) (Ms : ι → ModuleCat.{w} Λ)

/-- **The Cech complex of a covering arrow with values in a product of skyscraper sheaves is exact in
degrees `≥ 1`.** -/
theorem god_cech_exactAt (hf : Sieve.ofArrows _ (fun _ : Unit => f) ∈ J W) (n : ℕ) :
    ((alternatingCofaceMapComplex (ModuleCat.{w} Λ)).obj
      ((Arrow.mk f).cechNerve.rightOp ⋙ (∏ᶜ fun i => (Φs i).skyscraperSheaf (Ms i)).obj)).ExactAt (n + 1) :=
  (godCodeg f Φs Ms hf).exactAt_succ n

end Sky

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

theorem eT_FVMap (T : (SY C).Etale) (s : (FV C Λ ρV).obj.obj (op (tx T))) :
    eT Λ ρW T (((FVMap Λ ρV ρW f hf).hom.app (op (tx T))).hom s) =
      ((cMap Λ f).hom.app (op (tx T))).hom (eT Λ ρV T s) := by
  let s1 : (VX A Λ V).obj.obj (op (tp T)) := s.1
  change ((VX A Λ W).obj.map (sec T 1).op).hom (((cMap Λ f).hom.app (op (tp T))).hom s1) =
    ((cMap Λ f).hom.app (op (tx T))).hom (((VX A Λ V).obj.map (sec T 1).op).hom s1)
  exact (app_map (cMap Λ f) (sec T 1) s1).symm

theorem FVMap_unitFV (v : V) :
    ((FVMap Λ ρV ρW f hf).hom.app (op (tx (etId (SY C))))).hom (unitFV Λ ρV v) = unitFV Λ ρW (f v) := by
  refine (eT Λ ρW (etId (SY C))).injective ((eT_FVMap Λ ρV ρW f hf _ _).trans ?_)
  rw [unitFV, unitFV, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, cMap_constUnit]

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

variable {Λ}

/-- **The stalk of `0 → G → P → Λ_X → 0` is an extension of Galois representations.** -/
theorem isRepExt_stalk {G P : EtSh Λ X} {f : G ⟶ P} {g : P ⟶ unitSh Λ X} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) :
    IsRepExt (galRep Λ G x) (galRep Λ P x) (((geomPtAt x).stalkF Λ).map f).hom
      (unitCoord Λ x ∘ₗ (((geomPtAt x).stalkF Λ).map g).hom) where
  inj := (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ f).1 hS.mono_f x)
  exact := by
    have hex := (exact_iff_stalk Λ _).1 hS.exact x
    have hz : (((geomPtAt x).stalkF Λ).map g).hom ∘ₗ (((geomPtAt x).stalkF Λ).map f).hom = 0 := by
      rw [← ModuleCat.hom_comp, ← Functor.map_comp, hfg, Functor.map_zero, ModuleCat.hom_zero]
    have hk : LinearMap.ker (unitCoord Λ x ∘ₗ (((geomPtAt x).stalkF Λ).map g).hom) =
        LinearMap.ker (((geomPtAt x).stalkF Λ).map g).hom := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.comp_apply]
      constructor
      · intro hv
        exact unitCoord_injective Λ x (hv.trans (map_zero _).symm)
      · intro hv
        rw [hv, map_zero]
    rw [hk]
    refine le_antisymm (LinearMap.range_le_ker_iff.2 hz) ?_
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
    exact hex
  equiv_i σ := galRep_natural Λ f x σ
  equiv_p σ := by
    rw [LinearMap.comp_assoc, galRep_natural Λ g x σ, galRep_unitSh, LinearMap.id_comp]

end General

section Spec

end Spec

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

variable [R.PreservesZeroMorphisms]

variable [L.PreservesMonomorphisms]

variable {A : C} {B : D} (eAB : L.obj A ≅ B)

variable [HasExt.{w} C] [HasExt.{w} D]

include adj eAB in
/-- **`Ext^(n+3)(A, R N) = 0`** when `Ext^(n+1)(A, R¹R N) = 0` (and `Ext²(B, -) = 0`, `R²R = 0`). -/
theorem H_push_eq_zero_of_R1 (hη : ∀ (M : D) (e : Ext.{w} B M 2), e = 0)
    (hR : ∀ M : D, IsZero (R1 R (Qt M))) (n : ℕ) (N : D)
    (h1 : ∀ e : Ext.{w} A (R1 R N) (n + 1), e = 0) (e : Ext.{w} A (R.obj N) (n + 3)) : e = 0 := by
  have : Injective (presA R N).X₂ := injective_push adj (Injective.under N)
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presA_shortExact adj N) e
    (Ext.eq_zero_of_injective _) (show n + 2 + 1 = n + 3 from rfl)
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presB_shortExact R N) x₃
    (H_push_Qt_eq_zero adj eAB hη hR (n + 1) N _) (show n + 1 + 1 = n + 2 from rfl)
  rw [h1 y, Ext.zero_comp, Ext.zero_comp]

end LerayG

open RamanujanPetersson.EtSheaves

universe u

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_PtCd =====
section

/-!
# S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)

`X ≅ Spec κ(x0)` (`IsIso (X.fromSpecResidueField x0)`), `G = Gal x0`.

* `PtH2 x0 F`: every locally constant 2-cocycle of `G` in `F_x̄` is the coboundary of a locally constant cochain;
* `coboundary_of_coker`: if `PtH2 x0 F`, every locally constant 1-cocycle in `(I/F)_x̄` (`F ↪ I` injective) is a
  coboundary (lift it to `I_x̄`, correct the lift by a cochain in `F_x̄`, use `coboundary_of_injective`);
* `h1_coker_eq_zero`: then `H¹(X, I/F) = 0` (an extension of `Λ_X` by `I/F` splits on stalks, hence as sheaves);
* **`pt_H_eq_zero`**: if `PtH2 x0 F` for all `F`, then `H^(n+2)(X, F) = 0` (dimension shifting);
* **`pt_H_eq_zero_of_hypL`**: the same when `Gal x0` satisfies `HypL ℓ` and `ℓ^k = 0` in `Λ` (`h2_lcCob`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- `PtH2` from `HypL ℓ (Gal x0)` when `ℓ^k = 0` in `Λ`. -/
theorem ptH2_of_hypL (l : ℕ) [Fact l.Prime] (hL : HypL l (Gal x0)) (k : ℕ) (hΛ : ((l ^ k : ℕ) : Λ) = 0)
    (F : EtSh Λ X) : PtH2 x0 F := fun _ hf hc =>
  h2_lcCob l hL k (galRep_isDiscrete x0 F) (fun m => by rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]) hf hc

end RamanujanPetersson.EtCompact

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

/-- `PtH2Sub` from `HypL ℓ (Gal x0)` when `ℓ^k = 0` in `Λ`. -/
theorem ptH2Sub_of_hypL (l : ℕ) [Fact l.Prime] (hL : HypL l (Gal x0)) (k : ℕ) (hΛ : ((l ^ k : ℕ) : Λ) = 0)
    (H : Subgroup (Gal x0)) (hH : IsOpen (H : Set (Gal x0))) (F : EtSh Λ X) : PtH2Sub x0 H F := by
  intro f hf hc
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  exact h2_lcCob (ρ := (galRep Λ F x0).comp H.subtype) l (hypL_subgroup l hL H hH) k
    ((galRep_isDiscrete x0 F).comp_subtype H)
    (fun m => by rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]) hf hc

end RamanujanPetersson.EtCompact.PtSub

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

end B

variable (A) [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **A chart at `x` carrying a local lift of `b(1)`.** -/
theorem exists_chart_sc {Λ : Type} [CommRing Λ] {G C : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ C) [Epi φ]
    (b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C) (x : Spec (CommRingCat.of A)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (P₀ : PrimeSpectrum B),
      PrimeSpectrum.comap (algebraMap A B) P₀ = x ∧
      Subsingleton ((etPull (gen A)).obj (specEt A B)).left ∧ Nonempty (Fib A B) ∧
      (∀ a : Fib A B, RingHom.ker (phiB A a) ≤ P₀.asIdeal) ∧
      ∃ s : G.obj.obj (op (specEt A B)), (φ.hom.app (op (specEt A B))).hom s = Supp.sc b (specEt A B) := by
  obtain ⟨V, w, hw, s, hs⟩ := Supp.exists_local_sc φ b x
  obtain ⟨B, _, _, _, F, P₀, hP, huniq⟩ := exists_chart A V w
  obtain ⟨P, -, hPb⟩ := exists_prime_le (A := A) P₀
  refine ⟨B, inferInstance, inferInstance, inferInstance, P₀, ?_, subsingleton_pull huniq, nonempty_fib P hPb,
    fun a => ker_le huniq a P₀, (G.obj.map F.op).hom s, ?_⟩
  · exact (congrArg (fun f => f P₀) (MorphismProperty.Over.w F)).symm.trans
      ((congrArg (fun z => V.hom z) hP).trans hw)
  · have h1 := congrArg (fun ψ => ψ.hom s) (φ.hom.naturality F.op)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [h1, hs]
    exact Supp.sc_map b F

end RamanujanPetersson.EtCompact.Chart

end

end

-- ===== S4.Def_RP_EtCompact_KDecAt =====
section

/-!
# S4-EtCompact, part 58: Kummer decomposition of the obstruction at a fibre point (F7e3 of plan v5)

`stab a`: the stabiliser of a fibre point. **`exists_dec`**: for `q ∈ Q(g^* Spec B)` with germ `p m` at `a₀`, the
obstruction of `m` on `stab a₀` is `∑ i, (dlog(σ γ_i / γ_i)).val • e_i` with `γ_i ≠ 0`, `γ_i ^ d = φ_{a₀}(c_i)`,
`c_i ∈ B` (`KumDec.exists_kdec` on the stabiliser, then `FixFld.exists_pow_eq_of_fixed` with `n = d - 1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.KDecAt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer
  RamanujanPetersson.EtCompact.LT

variable {A : Type} [CommRing A] [IsDomain A]

variable {Λ : Type} [CommRing Λ]
  {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} {ι : Ns ⟶ I} {p : I ⟶ Q}

/-- **Kummer decomposition of the obstruction at `a₀`.** -/
theorem exists_dec (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hι : Function.Injective (((geomPtAt (x0 A)).stalkF Λ).map ι).hom)
    (hN' : ∀ (σ : Gal (x0 A)) (n : stalk Λ Ns (x0 A)),
      galRep Λ I (x0 A) σ ((((geomPtAt (x0 A)).stalkF Λ).map ι).hom n) = (((geomPtAt (x0 A)).stalkF Λ).map ι).hom n)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ Ns (x0 A), d • v = 0)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) (a₀ : Fib A B) (m : stalk Λ I (x0 A))
    (hm : (((geomPtAt (x0 A)).stalkF Λ).map p).hom m =
      ((geomPtAt (x0 A)).point.toPresheafFiber _ a₀ Q.obj).hom q) :
    ∃ (k : ℕ) (γ : Fin k → SeparableClosure (κ0 A)) (c : Fin k → B) (e : Fin k → stalk Λ Ns (x0 A)),
      (∀ i, γ i ≠ 0) ∧ (∀ i, γ i ^ d = phiB A a₀ (c i)) ∧
      ∀ σ : Gal (x0 A), (galAct (x0 A) σ).app _ a₀ = a₀ →
        Obs.obs (galRep Λ I (x0 A)) (((geomPtAt (x0 A)).stalkF Λ).map ι).hom m σ =
          ∑ i, (dlog hζ (σ (γ i) / γ i)).val • e i := by
  have : NeZero ((d : ℕ) : SeparableClosure (κ0 A)) := ⟨by
    rw [← map_natCast (algebraMap A (SeparableClosure (κ0 A)))]
    exact (hdA.map _).ne_zero⟩
  have hΓ : ∀ σ ∈ stab a₀, ∃ n, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom n = galRep Λ I (x0 A) σ m - m :=
    fun σ hσ => adm hex q a₀ m hm σ hσ
  obtain ⟨H, hHo, hH⟩ := exists_open_fix Λ I (x0 A) m
  let χ : stab a₀ → stalk Λ Ns (x0 A) :=
    fun σ => Obs.obs (galRep Λ I (x0 A)) (((geomPtAt (x0 A)).stalkF Λ).map ι).hom m σ
  have hχ : ∀ σ τ : stab a₀, χ (σ * τ) = χ σ + χ τ := fun σ τ => Obs.obs_mul hι hN' (hΓ σ σ.2) (hΓ τ τ.2)
  have hχc : IsLocallyConstant χ := Obs.isLocallyConstant_obs hι hN' (stab a₀) hΓ hHo hH
  have hfin : (Set.range χ).Finite := Obs.finite_range_obs hι hN' (stab a₀) hΓ hHo hH
  obtain ⟨κ, _, β, e, hβ, hdec⟩ := KumDec.exists_kdec hζ (fun σ _ => hζG σ)
    (fun x _ => IsSepClosed.exists_pow_nat_eq x d) hd χ hχ hχc hfin
  have hfix : ∀ j, ∃ c : B, ∃ s : A, s ≠ 0 ∧
      ((β j : SeparableClosure (κ0 A)) * algebraMap A _ s) ^ (d - 1 + 1) = phiB A a₀ c := by
    intro j
    refine FixFld.exists_pow_eq_of_fixed (K := κ0 A) (phiB A a₀) (d - 1) (β j) fun σ hσ => ?_
    have : @Mono Scheme _ (specEt A B).left (Spec (CommRingCat.of B)) (𝟙 (specEt A B).left) :=
      IsIso.mono_of_iso (𝟙 (specEt A B).left)
    have hσΓ : σ ∈ stab a₀ := FibPt.galAct_eq_of_phi (x0 A) (gen A) (specEt A B) (𝟙 _) σ a₀ hσ
    rw [Nat.sub_add_cancel NeZero.one_le]
    exact hβ j σ hσΓ
  choose c s hs hcs using hfix
  have hne : ∀ j, algebraMap A (SeparableClosure (κ0 A)) (s j) ≠ 0 :=
    fun j h => hs j (Chart.alg_injective (h.trans (map_zero _).symm))
  let eq := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun i => (β (eq.symm i) : _) * algebraMap A _ (s (eq.symm i)), fun i => c (eq.symm i),
    fun i => e (eq.symm i), fun i => mul_ne_zero (β _).ne_zero (hne _), fun i => ?_, fun σ hσ => ?_⟩
  · have := hcs (eq.symm i)
    rwa [Nat.sub_add_cancel NeZero.one_le] at this
  · refine (hdec (⟨σ, hσ⟩ : stab a₀)).trans ?_
    rw [← Equiv.sum_comp eq.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hσs : σ (algebraMap A (SeparableClosure (κ0 A)) (s (eq.symm i))) =
        algebraMap A (SeparableClosure (κ0 A)) (s (eq.symm i)) := by
      rw [IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A)), AlgEquiv.commutes]
    have hk : kchar hζ (β (eq.symm i)) (⟨σ, hσ⟩ : stab a₀) =
        dlog hζ (σ ((β (eq.symm i) : SeparableClosure (κ0 A)) * algebraMap A _ (s (eq.symm i))) /
          ((β (eq.symm i) : SeparableClosure (κ0 A)) * algebraMap A _ (s (eq.symm i)))) := by
      rw [map_mul, hσs, mul_div_mul_right _ _ (hne _)]
      rfl
    rw [hk]

end RamanujanPetersson.EtCompact.KDecAt

end

end

-- ===== S4.Def_RP_EtArtinVan_FinH =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover

`C` a Galois cover `π : Y = Spec B → X = Spec A` with group `G`.

* `prEt C`: `π` as an etale `X`-scheme; **`card_fiber`**: every geometric fibre of `π` has `|G|` points;
* `push_pr_preservesFiniteColimits`: `π_*` is exact;
* `svIso : SV ≅ π_* π^* V_X` (definitional), `resVX : π^* V_X ≅ V_Y`.
`finH` (`H^n(X, π_* G) ≃ H^n(Y, G)`) is in `FinH2`, `svH` (`H^n(X, SV) ≃ H^n(Y, V_Y)`) in `FinH3`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtShap

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

variable (Λ : Type) [CommRing Λ]

/-- **`π_*` is exact.** -/
theorem push_pr_preservesFiniteColimits : PreservesFiniteColimits (push (pr C) Λ) := by
  have : QuasiCompact (prEt C).hom := (inferInstance : QuasiCompact (pr C))
  have : IsSeparated (prEt C).hom := (inferInstance : IsSeparated (pr C))
  exact push_preservesFiniteColimits_of_deg Λ (prEt C) (Nat.card C.G) (card_fiber C)

end RamanujanPetersson.EtArtinVan.Lisse

end

end


