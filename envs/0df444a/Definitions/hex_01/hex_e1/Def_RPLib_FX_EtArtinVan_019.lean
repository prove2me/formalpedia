-- Prove2me | Definitions.hex_01.hex_e1.Def_RPLib_FX_EtArtinVan_019
-- name    : RPLib_FX_EtArtinVan_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:32:39.216264+00:00
-- url     : https://prove2.me/theorems/01e1a281-b8d5-5d16-b79f-b1f90870eb87
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 019
-- statement:
--   File 019 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_FVRes`: S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse
--   * `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtCompact_Twist`: S4-EtCompact, part 45: every Galois character is an obstruction (P2 of curve core v4)
--   * `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
--   * `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
--   * `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
--   * `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
--   * `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
--   * `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
--   * `S4.Def_RP_EtArtinVan_FinH3`: S4-EtArtinVan, O3-LISSE (b3''): `H^n(X, SV) ≃ H^n(Y, V_Y)`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_fb.hex_f1.Def_RPLib_FX_EtArtinVan_018

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 019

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
* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtCompact_Twist`: S4-EtCompact, part 45: every Galois character is an obstruction (P2 of curve core v4)
* `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
* `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
* `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
* `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
* `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
* `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
* `S4.Def_RP_EtArtinVan_FinH3`: S4-EtArtinVan, O3-LISSE (b3''): `H^n(X, SV) ≃ H^n(Y, V_Y)`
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

/-- **`F_V` is lisse** for a finite `Λ`-module `V`. -/
theorem isLisse_FV [Module.Finite Λ V] : IsLisse Λ (FV C Λ ρ) := fun x => by
  obtain ⟨y, hy⟩ := pr_surjective C x
  exact ⟨MorphismProperty.Over.mk ⊤ (pr C) inferInstance, y, hy, ModuleCat.of Λ V, inferInstance,
    ⟨pullIso Λ ρ⟩⟩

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

/-- **`τ` acts on the stalk of `F_V` at `t ≫ π` by `ρ (actOf τ)`.** -/
theorem stalkAut_stalkFV (t : GeomPt (SY C)) (τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω))
    (hτ : τ ≫ (t.map (pr C)).pt = (t.map (pr C)).pt) (v : V) :
    (((t.map (pr C)).stalkAut Λ τ hτ).app (FV C Λ ρ)).hom ((stalkFV Λ ρ t).inv.hom v) =
      (stalkFV Λ ρ t).inv.hom (ρ (actOf t τ hτ) v) :=
  stalkAut_stalkFV_inv Λ ρ t (actOf t τ hτ) τ hτ (actOf_spec t τ hτ) v

end RamanujanPetersson.EtSheaves.TorSec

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

/-- **The stalk of `F_V` at a geometric point `s` of `X` with a lift `l` to `Y` is `V`.** -/
def stalkFVAt (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt) :
    (s.stalkF Λ).obj (FV C Λ ρ) ≅ ModuleCat.of Λ V :=
  eqToIso (congrArg (fun p : GeomPt (SX A) => (p.stalkF Λ).obj (FV C Λ ρ)) (liftPt_map s l hl).symm) ≪≫
    stalkFV Λ ρ (liftPt s l)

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

theorem specField_homEquiv_apply (F G : EtSh Λ X) (φ : F ⟶ G) :
    (specField_homEquiv x0 Λ F G φ).1 = (((geomPtAt x0).stalkF Λ).map φ).hom := rfl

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

variable {Λ : Type} [CommRing Λ]

/-- **`Λ_U ≅ g_*Λ_η`** on `U = Spec A`, `g : Spec κ(η) ⟶ U`. -/
def unitIsoPush : unitSh Λ (Spec (CommRingCat.of A)) ≅ (push (gη A) Λ).obj (unitSh Λ _) :=
  have := isIso_uC_genPt A (Λ := Λ)
  asIso (uC (gη A) (ModuleCat.of Λ Λ))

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

end Full

section Rep

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- The **fibre representation** of a lisse `F`: `π₁` acting on the generic stalk `F_η̄` (the Galois action
factors through `genToPi1` by `galRep_unram`). -/
def fibRep (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F) :
    Representation Λ (Pi1 A K) (stalk Λ F (genPt A)) :=
  (Units.coeHom (Module.End Λ (stalk Λ F (genPt A)))).comp
    ((genToPi1 A K).liftOfSurjective (genToPi1_surjective A K) (fibRepU A K F hF))

theorem fibRep_genToPi1 (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F) (σ : Gal (genPt A)) :
    fibRep A K F hF (genToPi1 A K σ) = galRep Λ F (genPt A) σ :=
  congrArg Units.val ((genToPi1 A K).liftOfRightInverse_comp_apply
    (Function.surjInv (genToPi1_surjective A K)) (Function.rightInverse_surjInv (genToPi1_surjective A K))
    (fibRepU A K F hF) σ)

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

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

end Mod

variable [IsIso (X.fromSpecResidueField x0)]

/-- **`H¹(Gal, I_x̄) = 0` in the form needed for P2**: every additive `χ : Gal x0 → N_x̄` with open kernel is
`σ ↦ σ m - m` for some `m ∈ I_x̄`. -/
theorem exists_twist_lift {N I : EtSh Λ X} (hN : ∀ (σ : Gal x0) (v : stalk Λ N x0), galRep Λ N x0 σ v = v)
    [Injective I] (ι : N ⟶ I) [Mono ι] (χ : Gal x0 → stalk Λ N x0)
    (hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ)
    (hχc : ∃ H : Subgroup (Gal x0), IsOpen (H : Set (Gal x0)) ∧ ∀ σ ∈ H, χ σ = 0) :
    ∃ m : stalk Λ I x0, ∀ σ : Gal x0,
      galRep Λ I x0 σ m - m = (((geomPtAt x0).stalkF Λ).map ι).hom (χ σ) := by
  obtain ⟨H, hHo, hH⟩ := hχc
  obtain ⟨E, e, he⟩ := specField_essSurj x0 Λ (twRep x0 χ hχ) (fun v => ⟨H, hHo, fun σ hσ => by
    rw [twRep_apply, hH σ hσ, smul_zero, add_zero]⟩)
  have hE : ∀ σ w, galRep Λ E x0 σ (e.symm w) = e.symm (twRep x0 χ hχ σ w) := fun σ w => by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let jl : stalk Λ N x0 →ₗ[Λ] stalk Λ E x0 := e.symm.toLinearMap ∘ₗ LinearMap.inl Λ (stalk Λ N x0) Λ
  have hjl : ∀ v, jl v = e.symm (v, 0) := fun v => rfl
  have hj : ∀ σ : Gal x0, jl ∘ₗ galRep Λ N x0 σ = galRep Λ E x0 σ ∘ₗ jl := fun σ => by
    refine LinearMap.ext fun v => ?_
    show e.symm (galRep Λ N x0 σ v, 0) = galRep Λ E x0 σ (e.symm (v, 0))
    rw [hN σ v, hE, twRep_apply, zero_smul, add_zero]
  let j : N ⟶ E := (specField_homEquiv x0 Λ N E).symm ⟨jl, hj⟩
  have hjs : (((geomPtAt x0).stalkF Λ).map j).hom = jl := by
    have := congrArg Subtype.val ((specField_homEquiv x0 Λ N E).apply_symm_apply ⟨jl, hj⟩)
    rwa [specField_homEquiv_apply] at this
  have : Mono j := by
    rw [mono_iff_stalk]
    intro x
    have := subsingleton_of_isIso x0
    rw [Subsingleton.elim x x0]
    refine (ModuleCat.mono_iff_injective _).2 ?_
    show Function.Injective (((geomPtAt x0).stalkF Λ).map j).hom
    rw [hjs]
    intro v w hvw
    rw [hjl, hjl] at hvw
    exact congrArg Prod.fst (e.symm.injective hvw)
  let φ : E ⟶ I := Injective.factorThru ι j
  have hφ : j ≫ φ = ι := Injective.comp_factorThru ι j
  refine ⟨(((geomPtAt x0).stalkF Λ).map φ).hom (e.symm (0, 1)), fun σ => ?_⟩
  have hnat := LinearMap.congr_fun (galRep_natural Λ φ x0 σ) (e.symm (0, 1))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hnat
  have h2 : e.symm (twRep x0 χ hχ σ (0, 1)) - e.symm (0, 1) = jl (χ σ) := by
    rw [← map_sub, twRep_apply, hjl]
    congr 1
    ext <;> simp
  have h3 : (((geomPtAt x0).stalkF Λ).map φ).hom ((((geomPtAt x0).stalkF Λ).map j).hom (χ σ)) =
      (((geomPtAt x0).stalkF Λ).map ι).hom (χ σ) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, hφ]
  rw [← hnat, hE, ← map_sub, h2, ← hjs, h3]

end RamanujanPetersson.EtCompact.Twist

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

section Char

end Char

variable (A : Type) [CommRing A] [IsDomain A]

section Alpha

variable {Λ : Type} [CommRing Λ] {Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))}

/-- The map `Λ_Y ⟶ Q` with stalk `v ↦ v • y₀`, for a Galois-fixed `y₀ ∈ Q_x̄`. -/
def alpha (y₀ : stalk Λ Q (x0 A)) (hy : ∀ σ, galRep Λ Q (x0 A) σ y₀ = y₀) : unitSh Λ _ ⟶ Q :=
  (specField_homEquiv (x0 A) Λ (unitSh Λ _) Q).symm
    ⟨(LinearMap.toSpanSingleton Λ _ y₀) ∘ₗ (constStalkIso Λ (geomPtAt (x0 A)) (ModuleCat.of Λ Λ)).hom.hom,
      fun σ => by
        rw [galRep_unitSh, LinearMap.comp_id]
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.map_smul, hy]⟩

end Alpha

section Main

end Main

end RamanujanPetersson.EtCompact.GlobQ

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

theorem stalkFVAt_FVMap_mk (Ω : Type) [Field Ω] [IsSepClosed Ω] (pt : Spec (CommRingCat.of Ω) ⟶ SX A)
    (l : Spec (CommRingCat.of Ω) ⟶ SY C) (hl : l ≫ pr C = pt) (v : V) :
    (((GeomPt.mk Ω pt).stalkF Λ).map (FVMap Λ ρV ρW f hf)).hom
        ((stalkFVAt Λ ρV (GeomPt.mk Ω pt) l hl).inv.hom v) =
      (stalkFVAt Λ ρW (GeomPt.mk Ω pt) l hl).inv.hom (f v) := by
  subst hl
  exact stalkFV_FVMap Λ ρV ρW f hf (liftPt (GeomPt.mk Ω (l ≫ pr C)) l) v

end TorSec

end RamanujanPetersson.EtSheaves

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

/-- **Cocycles in `(I/F)_x̄` are coboundaries** when `H²(Gal x0, F_x̄) = 0`. -/
theorem coboundary_of_coker (F : EtSh Λ X) (hF : PtH2 x0 F)
    {c : Gal x0 → stalk Λ (cokernel (Injective.ι F)) x0}
    (hc : IsCocycle (galRep Λ (cokernel (Injective.ι F)) x0) c) (hcl : IsLocallyConstant c) :
    ∃ m₀, ∀ g, c g = galRep Λ (cokernel (Injective.ι F)) x0 g m₀ - m₀ := by
  set ρQ := galRep Λ (cokernel (Injective.ι F)) x0
  set ρI := galRep Λ (Injective.under F) x0
  set ρF := galRep Λ F x0
  set ι := (((geomPtAt x0).stalkF Λ).map (Injective.ι F)).hom
  set π := (((geomPtAt x0).stalkF Λ).map (cokernel.π (Injective.ι F))).hom
  have hP := injPres_shortExact F
  have hinj : Function.Injective ι :=
    (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ _).1 hP.mono_f x0)
  have hsurj : Function.Surjective π :=
    (ModuleCat.epi_iff_surjective _).1 ((epi_iff_stalk Λ _).1 hP.epi_g x0)
  have hex : LinearMap.ker π ≤ LinearMap.range ι := by
    have := (exact_iff_stalk Λ _).1 hP.exact x0
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at this
    exact this
  have hπι : ∀ y, π (ι y) = 0 := fun y => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← CategoryTheory.Functor.map_comp, cokernel.condition,
      CategoryTheory.Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hιeq : ∀ g y, ι (ρF g y) = ρI g (ι y) := fun g y =>
    LinearMap.congr_fun (galRep_natural Λ (Injective.ι F) x0 g) y
  have hπeq : ∀ g y, π (ρI g y) = ρQ g (π y) := fun g y =>
    LinearMap.congr_fun (galRep_natural Λ (cokernel.π (Injective.ι F)) x0 g) y
  obtain ⟨b, hbπ, hbl⟩ : ∃ b : Gal x0 → stalk Λ (Injective.under F) x0, (∀ g, π (b g) = c g) ∧
      IsLocallyConstant b :=
    ⟨fun g => Function.surjInv hsurj (c g), fun g => Function.surjInv_eq hsurj _,
      by exact hcl.comp (Function.surjInv hsurj)⟩
  have hρI := galRep_isDiscrete x0 (Injective.under F)
  have hf2l : IsLocallyConstant fun p : Gal x0 × Gal x0 => ρI p.1 (b p.2) - b (p.1 * p.2) + b p.1 := by
    have h1 : IsLocallyConstant fun p : Gal x0 × Gal x0 => ρI p.1 (b p.2) :=
      hρI.lc_apply continuous_fst (hbl.comp_continuous continuous_snd)
    have h2 : IsLocallyConstant fun p : Gal x0 × Gal x0 => b (p.1 * p.2) := hbl.comp_continuous continuous_mul
    have h3 : IsLocallyConstant fun p : Gal x0 × Gal x0 => b p.1 := hbl.comp_continuous continuous_fst
    exact (h1.comp₂ h2 (· - ·)).comp₂ h3 (· + ·)
  have hmem : ∀ p : Gal x0 × Gal x0, ∃ y, ι y = ρI p.1 (b p.2) - b (p.1 * p.2) + b p.1 := by
    intro p
    refine LinearMap.mem_range.1 (hex (LinearMap.mem_ker.2 ?_))
    rw [map_add, map_sub, hπeq, hbπ, hbπ, hbπ, hc p.1 p.2]
    abel
  choose f' hf' using hmem
  have hf'l : IsLocallyConstant f' := by
    refine IsLocallyConstant.desc f' ι ?_ hinj
    have : (⇑ι ∘ f') = fun p : Gal x0 × Gal x0 => ρI p.1 (b p.2) - b (p.1 * p.2) + b p.1 := funext hf'
    rw [this]
    exact hf2l
  have hf'c : ∀ g h j : Gal x0, f' (g * h, j) + f' (g, h) = ρF g (f' (h, j)) + f' (g, h * j) := by
    intro g h j
    apply hinj
    rw [map_add, map_add, hιeq, hf', hf', hf', hf']
    simp only [map_add, map_sub, map_mul, Module.End.mul_apply, mul_assoc]
    abel
  obtain ⟨a, hal, ha⟩ := hF f' hf'l hf'c
  have hb'c : IsCocycle ρI (fun g => b g - ι (a g)) := by
    intro g h
    have e1 := hf' (g, h)
    rw [ha g h, map_add, map_sub, hιeq] at e1
    simp only at e1 ⊢
    rw [← sub_eq_zero, ← sub_eq_zero.2 e1]
    simp only [map_sub]
    abel
  have hb'l : IsLocallyConstant fun g => b g - ι (a g) := hbl.comp₂ (hal.comp ι) (· - ·)
  obtain ⟨m₀, hm₀⟩ := coboundary_of_injective x0 (Injective.under F) hb'c hb'l
  refine ⟨π m₀, fun g => ?_⟩
  have hm : b g - ι (a g) = ρI g m₀ - m₀ := hm₀ g
  rw [← hbπ g, ← hπeq, ← map_sub, ← hm, map_sub, hπι, sub_zero]

end RamanujanPetersson.EtCompact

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

theorem cechExact_god (F : EtSh Λ Y) : CechExact Λ (god Λ F) :=
  fun _ _ f _ _ hf n => god_cech_exactAt' Λ F f hf n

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

/-- **`H`-cocycles in an injective sheaf are coboundaries** (`H` open in `Gal x0`). -/
theorem coboundary_of_injective_sub (I : EtSh Λ X) [Injective I] (H : Subgroup (Gal x0))
    (hH : IsOpen (H : Set (Gal x0))) {b : H → stalk Λ I x0}
    (hb : IsCocycle ((galRep Λ I x0).comp H.subtype) b) (hbl : IsLocallyConstant b) :
    ∃ m₀ : stalk Λ I x0, ∀ g : H, b g = galRep Λ I x0 g m₀ - m₀ := by
  set ρ := galRep Λ I x0 with hρdef
  set σI := ρ.comp H.subtype with hσI
  have : Finite (CoInd.RC H) := finite_rc x0 H hH
  have : Fintype (CoInd.RC H) := Fintype.ofFinite _
  have hσd : IsDiscreteRep σI := (galRep_isDiscrete x0 I).comp_subtype H
  set E := extRep σI b hb with hEdef
  have hEd : IsDiscreteRep E := by
    intro v
    obtain ⟨K, hK, hv⟩ := hσd v.1
    refine ⟨repStab E v, Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      (Filter.inter_mem (hK.mem_nhds K.one_mem)
        ((hbl.isOpen_fiber 0).mem_nhds (show b 1 ∈ ({0} : Set (stalk Λ I x0)) from hb.map_one))) ?_),
      fun σ hσ => hσ⟩
    rintro σ ⟨hσK, hσ0⟩
    show E σ v = v
    rw [hEdef, extRep_apply, hv σ hσK, show b σ = 0 from hσ0, smul_zero, add_zero]
  have hinl : ∀ h : H, LinearMap.inl Λ (stalk Λ I x0) Λ ∘ₗ σI h = E h ∘ₗ LinearMap.inl Λ (stalk Λ I x0) Λ :=
    fun h => LinearMap.ext fun m => (extRep_inl σI hb h m).symm
  obtain ⟨g, hg, hgeq⟩ := inj_extend x0 I (CoInd.rep_isDiscrete H hH hσd) (CoInd.rep_isDiscrete H hH hEd)
    (CoInd.map H (LinearMap.inl Λ (stalk Λ I x0) Λ) hinl)
    (CoInd.map_injective H _ hinl LinearMap.inl_injective) (fun τ => LinearMap.ext fun f => rfl)
    (CoInd.counit H ρ) (fun τ => LinearMap.ext fun f => CoInd.counit_rep H ρ τ f)
  refine (exists_retraction_iff σI hb).1 ⟨g ∘ₗ CoInd.unit H E, LinearMap.ext fun m => ?_,
    fun s => LinearMap.ext fun v => ?_⟩
  · show g (CoInd.unit H E (LinearMap.inl Λ (stalk Λ I x0) Λ m)) = m
    rw [← CoInd.map_unit H _ hinl m]
    exact (LinearMap.congr_fun hg (CoInd.unit H σI m)).trans (CoInd.counit_unit H ρ m)
  · show g (CoInd.unit H E (E s v)) = σI s (g (CoInd.unit H E v))
    rw [CoInd.unit_equivariant H E s v]
    exact LinearMap.congr_fun (hgeq s) (CoInd.unit H E v)

end RamanujanPetersson.EtCompact.PtSub

end

end

-- ===== S4.Def_RP_EtCompact_GenStalk =====
section

/-!
# S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point

`A` an integrally closed domain, `g = gen A : Y = Spec κ(η) ⟶ U = Spec A`, `x̄0 = geomPtAt x0`, `p : I ⟶ Q` on `Y`.

* **`exists_lift_std`**: a section `q` of `Q` over `g^* Spec B` whose germ at `a` is `p(m)` lifts to `I` over
  `g^* Spec S` for an étale `A`-subalgebra `S ⊆ Ω` with `fibOf S.val ↦ a` (`S ⊇ φ_a(B)` and a finite fixing set
  of `m`, `StdSub.exists_sub`; one Galois orbit on the fibre, `GalLift.exists_lift_of_fixed`);
* **`epi_push`**: for `p` epi, `(g_* p)` is epi on the stalks at the point `comapPt g x̄0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenStalk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT
  RamanujanPetersson.EtCompact.FibMk

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]
  {I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} (p : I ⟶ Q)

/-- **Lifting through a standard étale subalgebra of `Ω`.** -/
theorem exists_lift_std (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] (a : Fib A B)
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) (m : stalk Λ I (x0 A))
    (hm : (((geomPtAt (x0 A)).stalkF Λ).map p).hom m =
      ((geomPtAt (x0 A)).point.toPresheafFiber _ a Q.obj).hom q) :
    ∃ (S : Subalgebra A (SeparableClosure (κ0 A))) (_ : Algebra.Etale A S) (ψ : B →ₐ[A] S)
      (f : I.obj.obj (op ((etPull (gen A)).obj (specEt A S)))),
      fmap A ψ (fibOf S.val) = a ∧
        (p.hom.app _).hom f = (Q.obj.map ((etPull (gen A)).map (specEtMap ψ)).op).hom q := by
  classical
  obtain ⟨T, hT⟩ := exists_fin_fix Λ I (x0 A) m
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := A) (A := B)
  let φ := phiB A a
  obtain ⟨S, hSet, hTS, huniq⟩ := StdSub.exists_sub (A := A) (κ0 A) (T ∪ G.image φ)
  have hφS : ∀ c, φ c ∈ S := by
    have hle : Algebra.adjoin A (G : Set B) ≤ S.comap φ :=
      Algebra.adjoin_le fun g hg => hTS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
    intro c
    have hc : c ∈ Algebra.adjoin A (G : Set B) := by
      rw [hG]
      exact Algebra.mem_top
    exact hle hc
  let ψ : B →ₐ[A] S := φ.codRestrict S hφS
  have hfb : fmap A ψ (fibOf S.val) = a := fib_ext fun c => by
    rw [← phiB_map, phiB_fibOf]
    rfl
  let qS := (Q.obj.map ((etPull (gen A)).map (specEtMap ψ)).op).hom q
  have hb : ((geomPtAt (x0 A)).point.toPresheafFiber _ (fibOf S.val) Q.obj).hom qS =
      ((geomPtAt (x0 A)).point.toPresheafFiber _ a Q.obj).hom q := by
    have hw := congrArg (fun φ => φ.hom q) (GrothendieckTopology.Point.toPresheafFiber_w
      (Φ := (geomPtAt (x0 A)).point) ((etPull (gen A)).map (specEtMap ψ)) (fibOf S.val) Q.obj)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
    refine hw.trans ?_
    rw [← hfb]
    rfl
  have : Subsingleton ((etPull (gen A)).obj (specEt A S)).left :=
    Chart.subsingleton_pull fun P₁ P₂ h₁ h₂ => PrimeSpectrum.ext ((huniq _ h₁).trans (huniq _ h₂).symm)
  obtain ⟨f, hf⟩ := GalLift.exists_lift_of_fixed (x0 A) p ((etPull (gen A)).obj (specEt A S)) qS (fun a' => by
    obtain ⟨τ, hτ⟩ := FibPt.exists_galAct_eq (x0 A) (fibOf S.val) a'
    refine ⟨galRep Λ I (x0 A) τ m, fun σ hσ => ?_, ?_⟩
    · have hρ : (galAct (x0 A) (τ⁻¹ * σ * τ)).app _ (fibOf S.val) = fibOf S.val := by
        rw [galAct_mul, galAct_mul, hτ, hσ, ← hτ, ← galAct_mul, inv_mul_cancel, galAct_one]
      have hm' : galRep Λ I (x0 A) (τ⁻¹ * σ * τ) m = m := hT _ fun t ht =>
        fix_of_galAct S (τ⁻¹ * σ * τ) hρ t (hTS t (Finset.mem_union_left _ ht))
      rw [← galRep_mul_apply, show σ * τ = τ * (τ⁻¹ * σ * τ) by group, galRep_mul_apply, hm']
    · have h1 := LinearMap.congr_fun (galRep_natural Λ p (x0 A) τ) m
      simp only [LinearMap.comp_apply] at h1
      rw [h1, hm, ← hb, germ_galAct, hτ])
  exact ⟨S, hSet, ψ, f, hfb, hf⟩

end RamanujanPetersson.EtCompact.GenStalk

end

end

-- ===== S4.Def_RP_EtArtinVan_FinH3 =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b3''): `H^n(X, SV) ≃ H^n(Y, V_Y)`

**`svH`**: `SV = π_* π^* V_X`, `π^* V_X ≅ V_Y` and `finH`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtShap

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

variable (Λ : Type) [CommRing Λ] (V : Type) [AddCommGroup V] [Module Λ V]

/-- **`H^n(X, SV) ≃ H^n(Y, V_Y)`.** -/
def svH (n : ℕ) : H Λ (SV C Λ V) n ≃+ H Λ (constSh Λ (SY C) (ModuleCat.of Λ V)) n :=
  (Hiso Λ (svIso C Λ V ≪≫ (push (pr C) Λ).mapIso (resVX C Λ V)) n).trans (finH C Λ _ n)

end RamanujanPetersson.EtArtinVan.Lisse

end

end


