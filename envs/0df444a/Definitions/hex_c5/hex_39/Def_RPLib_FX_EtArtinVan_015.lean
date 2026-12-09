-- Prove2me | Definitions.hex_c5.hex_39.Def_RPLib_FX_EtArtinVan_015
-- name    : RPLib_FX_EtArtinVan_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:05:36.142312+00:00
-- url     : https://prove2.me/theorems/c539f436-4a64-5006-b185-ef364eeb6d56
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 015
-- statement:
--   File 015 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
--   * `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
--   * `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
--   * `S4.Def_RP_EtSheaves_UnramKer`: S4-EtSheaves, O10c part 5a: open kernel of a lisse Galois representation; ranges of normal embeddings
--   * `S4.Def_RP_EtSheaves_LocalEx`: S4-EtSheaves, O10f part c1: local existence of sections with prescribed generic germs
--   * `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
--   * `S4.Def_RP_EtCompact_PtSub2`: S4-EtCompact, A3: `H¹(H, (I/F)_x̄) = 0` and lifting `H`-fixed elements (`H` open in `Gal x0`)
--   * `S4.Def_RP_EtCompact_FibMk`: S4-EtCompact, B1b: fibre points from embeddings, and finite fixing sets
--   * `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
--   * `S4.Def_RP_EtCompact_GenUnit`: S4-EtCompact, D1: the unit `F ⟶ g_* g^* F` is an isomorphism at the generic point
--   * `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_f4.hex_8b.Def_RPLib_FX_EtArtinVan_012

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 015

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
* `S4.Def_RP_EtSheaves_GalCont`: S4-EtSheaves, part 24: the Galois action on stalks is continuous
* `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
* `S4.Def_RP_EtSheaves_UnramKer`: S4-EtSheaves, O10c part 5a: open kernel of a lisse Galois representation; ranges of normal embeddings
* `S4.Def_RP_EtSheaves_LocalEx`: S4-EtSheaves, O10f part c1: local existence of sections with prescribed generic germs
* `S4.Def_RP_EtCompact_PtInj`: S4-EtCompact, part 37: dimension shifting and cocycles in injective sheaves on a point (CC2b)
* `S4.Def_RP_EtCompact_PtSub2`: S4-EtCompact, A3: `H¹(H, (I/F)_x̄) = 0` and lifting `H`-fixed elements (`H` open in `Gal x0`)
* `S4.Def_RP_EtCompact_FibMk`: S4-EtCompact, B1b: fibre points from embeddings, and finite fixing sets
* `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
* `S4.Def_RP_EtCompact_GenUnit`: S4-EtCompact, D1: the unit `F ⟶ g_* g^* F` is an isomorphism at the generic point
* `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
-/

set_option autoImplicit false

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

variable (Λ : Type u) [CommRing Λ]

theorem galRep_apply (F : EtSh Λ X) (x : X) (σ : Gal x) :
    galRep Λ F x σ = (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F).hom := rfl

/-- **Stalk maps are Galois-equivariant.** -/
theorem galRep_natural {F G : EtSh Λ X} (φ : F ⟶ G) (x : X) (σ : Gal x) :
    (((geomPtAt x).stalkF Λ).map φ).hom ∘ₗ galRep Λ F x σ =
      galRep Λ G x σ ∘ₗ (((geomPtAt x).stalkF Λ).map φ).hom := by
  rw [galRep_apply, galRep_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, NatTrans.naturality]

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

end GeomPt

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- The germ at a lift `a` is fixed by every `σ` with `Spec σ ≫ a = a`. -/
theorem galRep_fix (F : EtSh Λ X) (x : X) (U : X.Etale) (a : (geomPtAt x).point.fiber.obj U)
    (z : F.val.obj (op U)) (σ : Gal x)
    (h : galSpec x σ ≫ ((geomPtAt x).liftOf a).left = ((geomPtAt x).liftOf a).left) :
    galRep Λ F x σ ((geomPtAt x).point.toPresheafFiber U a F.val z) =
      (geomPtAt x).point.toPresheafFiber U a F.val z := by
  rw [galRep_apply]
  exact GeomPt.stalkAut_fix (geomPtAt x) Λ _ _ F U a z h

/-- The germ of a section at a lift `a` has an open stabilizer. -/
theorem exists_open_fix_germ (F : EtSh Λ X) (x : X) (U : X.Etale) (a : (geomPtAt x).point.fiber.obj U)
    (z : F.val.obj (op U)) :
    ∃ H : Subgroup (Gal x), IsOpen (H : Set (Gal x)) ∧
      ∀ σ ∈ H, galRep Λ F x σ ((geomPtAt x).point.toPresheafFiber U a F.val z) =
        (geomPtAt x).point.toPresheafFiber U a F.val z := by
  obtain ⟨⟨u, φ⟩, hp⟩ :=
    (Scheme.SpecToEquivOfField (geomPtAt x).Ω U.left).symm.surjective ((geomPtAt x).liftOf a).left
  have hp' : Spec.map φ ≫ U.left.fromSpecResidueField u = ((geomPtAt x).liftOf a).left := hp
  have hw : ((geomPtAt x).liftOf a).left ≫ U.hom = (geomPtAt x).pt := Over.w ((geomPtAt x).liftOf a)
  have key : (Scheme.SpecToEquivOfField (geomPtAt x).Ω X).symm
      ⟨U.hom.base u, U.hom.residueFieldMap u ≫ φ⟩ = (geomPtAt x).pt := by
    change Spec.map (U.hom.residueFieldMap u ≫ φ) ≫ X.fromSpecResidueField (U.hom.base u) = _
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc]
    exact (congrArg (· ≫ U.hom) hp').trans hw
  have hpt : (Scheme.SpecToEquivOfField (geomPtAt x).Ω X) (geomPtAt x).pt =
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x)))⟩ :=
    (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).apply_symm_apply _
  have key2 : (⟨U.hom.base u, U.hom.residueFieldMap u ≫ φ⟩ :
      Σ y : X, X.residueField y ⟶ CommRingCat.of (geomPtAt x).Ω) =
      (Scheme.SpecToEquivOfField (geomPtAt x).Ω X) (geomPtAt x).pt := by
    rw [← key, Equiv.apply_symm_apply]
  obtain ⟨e, hφ⟩ := Scheme.SpecToEquivOfField_eq_iff.1 (key2.trans hpt)
  have e' : U.hom.base u = x := e
  subst e'
  have hφ' : ∀ r : X.residueField (U.hom.base u),
      φ.hom (U.hom.residueFieldMap u r) =
        algebraMap (X.residueField (U.hom.base u)) (SeparableClosure (X.residueField (U.hom.base u))) r :=
    fun r => congrArg (fun g => g.hom r) hφ
  let : Algebra (X.residueField (U.hom.base u)) (U.left.residueField u) :=
    (U.hom.residueFieldMap u).hom.toAlgebra
  have : Module.Finite (X.residueField (U.hom.base u)) (U.left.residueField u) := residueField_finite U.hom u
  let φ' : U.left.residueField u →ₐ[X.residueField (U.hom.base u)]
      SeparableClosure (X.residueField (U.hom.base u)) :=
    { toRingHom := φ.hom
      commutes' := hφ' }
  have : FiniteDimensional (X.residueField (U.hom.base u)) φ'.fieldRange :=
    LinearEquiv.finiteDimensional (AlgHom.equivFieldRange φ').toLinearEquiv
  refine ⟨φ'.fieldRange.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen _, fun σ hσ => ?_⟩
  apply galRep_fix
  have hfix : ∀ t : U.left.residueField u, σ (φ.hom t) = φ.hom t := fun t =>
    (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ (φ.hom t) ⟨t, rfl⟩
  have hc : φ ≫ CommRingCat.ofHom (σ : SeparableClosure (X.residueField (U.hom.base u)) →+*
      SeparableClosure (X.residueField (U.hom.base u))) = φ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact hfix t
  have hS : galSpec (U.hom.base u) σ ≫ Spec.map φ = Spec.map φ :=
    (Spec.map_comp φ _).symm.trans (congrArg Spec.map hc)
  rw [← hp']
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.left.fromSpecResidueField u) hS)

/-- **Every element of a stalk has an open stabilizer**: `F_x̄` is a discrete `Gal(κ(x)^sep/κ(x))`-module. -/
theorem exists_open_fix (F : EtSh Λ X) (x : X) (v : stalk Λ F x) :
    ∃ H : Subgroup (Gal x), IsOpen (H : Set (Gal x)) ∧ ∀ σ ∈ H, galRep Λ F x σ v = v := by
  obtain ⟨U, a, z, rfl⟩ := GrothendieckTopology.Point.toPresheafFiber_jointly_surjective
    (A := ModuleCat.{u} Λ) (geomPtAt x).point (P := F.val) v
  exact exists_open_fix_germ Λ F x U a z

end RamanujanPetersson.EtSheaves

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

variable (Λ : Type u) [CommRing Λ]

/-- `σ` moves the germ at `a` to the germ at `σ · a`. -/
theorem galRep_germ (F : EtSh Λ X) (σ : Gal x) (W : X.Etale) (a : (geomPtAt x).point.fiber.obj W)
    (z : F.obj.obj (op W)) :
    galRep Λ F x σ ((geomPtAt x).point.toPresheafFiber W a F.obj z) =
      (geomPtAt x).point.toPresheafFiber W ((galAct x σ).app W a) F.obj z := by
  rw [galRep_apply]
  exact GeomPt.stalkAut_toPresheafFiber (geomPtAt x) Λ _ _ F W a z

/-- **Germs at lifts with the same centre** differ by one Galois element, for all sheaves and sections at once. -/
theorem exists_germ_galRep (W : X.Etale) (a b : (geomPtAt x).point.fiber.obj W)
    (hab : ((geomPtAt x).liftOf a).left (IsLocalRing.closedPoint (SeparableClosure (X.residueField x))) =
      ((geomPtAt x).liftOf b).left (IsLocalRing.closedPoint (SeparableClosure (X.residueField x)))) :
    ∃ σ : Gal x, ∀ (F : EtSh Λ X) (z : F.obj.obj (op W)),
      (geomPtAt x).point.toPresheafFiber W b F.obj z =
        galRep Λ F x σ ((geomPtAt x).point.toPresheafFiber W a F.obj z) := by
  obtain ⟨σ, hσ⟩ := exists_galAct_eq x W a b hab
  exact ⟨σ, fun F z => by rw [galRep_germ, hσ]⟩

end Trans

end RamanujanPetersson.EtSheaves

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

/-- **The Galois representation on a lisse stalk has open kernel.** -/
theorem isOpen_ker_galRep {F : EtSh Λ X} (hF : IsLisse Λ F) (x : X) :
    IsOpen ((galRep Λ F x).ker : Set (Gal x)) := by
  have hfin : Module.Finite Λ (stalk Λ F x) := hF.finite_stalkF (geomPtAt x)
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose H hHo hH using fun v : stalk Λ F x => exists_open_fix Λ F x v
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hmem : (⋂ v ∈ s, (H v : Set (Gal x))) ∈ nhds (1 : Gal x) :=
    (Filter.biInter_finset_mem s).mpr fun v _ => (hHo v).mem_nhds (H v).one_mem
  refine Filter.mem_of_superset hmem fun σ hσ => ?_
  rw [Set.mem_iInter₂] at hσ
  show σ ∈ (galRep Λ F x).ker
  rw [MonoidHom.mem_ker]
  exact LinearMap.ext_on hs fun v hv => hH v σ (hσ v hv)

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

variable {F G : EtSh Λ X} (f : stalk Λ F x0 →ₗ[Λ] stalk Λ G x0)

/-- **Local existence**: on a chart trivialising `G` with at most one point over `x0`, every section of `F` has a
partner section of `G` whose generic germs are the images under the equivariant map `f`. -/
theorem exists_good (hf : ∀ (σ : Gal x0) (v : stalk Λ F x0), f (galRep Λ F x0 σ v) = galRep Λ G x0 σ (f v))
    {T : Scheme.{u}} (h : T ⟶ X) [Etale h] (M : ModuleCat.{u} Λ) (e : (pull h Λ).obj G ≅ constSh Λ T M)
    (huniq : ∀ w₁ w₂ : T, h w₁ = x0 → h w₂ = x0 → w₁ = w₂)
    (z : F.obj.obj (op ((etComp h).obj (etId T)))) :
    ∃ y : G.obj.obj (op ((etComp h).obj (etId T))),
      ∀ b : (geomPtAt x0).point.fiber.obj ((etComp h).obj (etId T)),
        ((geomPtAt x0).point.toPresheafFiber _ b G.obj).hom y =
          f (((geomPtAt x0).point.toPresheafFiber _ b F.obj).hom z) := by
  by_cases hne : Nonempty ((geomPtAt x0).point.fiber.obj ((etComp h).obj (etId T)))
  swap
  · exact ⟨0, fun b => (hne ⟨b⟩).elim⟩
  obtain ⟨b0⟩ := hne
  have hc0 : h (((geomPtAt x0).liftOf b0).left
      (IsLocalRing.closedPoint (SeparableClosure (X.residueField x0)))) = (geomPtAt x0).center :=
    (centre_over_chart x0 h b0).trans (center_geomPtAt x0).symm
  obtain ⟨t, -, htx⟩ := exists_geomPt_lift (Y := T) h (geomPtAt x0) _ hc0
  have key : ∀ P : GeomPt X, t.map h = P → ∃ b' : P.point.fiber.obj ((etComp h).obj (etId T)),
      ∀ v : (P.stalkF Λ).obj G, ∃ y : G.obj.obj (op ((etComp h).obj (etId T))),
        (P.point.toPresheafFiber _ b' G.obj).hom y = v := by
    rintro P rfl
    exact ⟨liftX h t t.top, fun v => exists_germ_of_triv h G M e t v⟩
  obtain ⟨b', hb'⟩ := key _ htx
  obtain ⟨y, hy⟩ := hb' (f (((geomPtAt x0).point.toPresheafFiber _ b' F.obj).hom z))
  refine ⟨y, fun b => ?_⟩
  have hab := huniq _ _ (centre_over_chart x0 h b') (centre_over_chart x0 h b)
  obtain ⟨σ, hσ⟩ := Trans.exists_germ_galRep x0 Λ ((etComp h).obj (etId T)) b' b hab
  exact (hσ G y).trans ((congrArg (galRep Λ G x0 σ) hy).trans ((hf σ _).symm.trans
    (congrArg f (hσ F z).symm)))

end LocalEx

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

theorem galRep_isDiscrete (F : EtSh Λ X) : IsDiscreteRep (galRep Λ F x0) := fun v => exists_open_fix Λ F x0 v

end Point

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_PtSub2 =====
section

/-!
# S4-EtCompact, A3: `H¹(H, (I/F)_x̄) = 0` and lifting `H`-fixed elements (`H` open in `Gal x0`)

* **`coboundary_of_coker_sub`**: `H`-cocycles in `(I/F)_x̄` are coboundaries when `H²(H, F_x̄) = 0`
  (`H`-version of `PtCd.coboundary_of_coker`, using `coboundary_of_injective_sub`);
* **`lift_fixed_sub`**: an `H`-fixed element of `(I/N)_x̄` lifts to an `H`-fixed element of `I_x̄` when
  `H`-cocycles in `N_x̄` are coboundaries.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSub

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- **Lifting `H`-fixed elements** through `I_x̄ → (I/N)_x̄` when `H`-cocycles in `N_x̄` are coboundaries. -/
theorem lift_fixed_sub (N : EtSh Λ X) (H : Subgroup (Gal x0))
    (hN : ∀ c : H → stalk Λ N x0, IsCocycle ((galRep Λ N x0).comp H.subtype) c → IsLocallyConstant c →
      ∃ m₀, ∀ g : H, c g = galRep Λ N x0 g m₀ - m₀)
    (y : stalk Λ (cokernel (Injective.ι N)) x0) (hy : ∀ s ∈ H, galRep Λ (cokernel (Injective.ι N)) x0 s y = y) :
    ∃ m : stalk Λ (Injective.under N) x0, (∀ s ∈ H, galRep Λ (Injective.under N) x0 s m = m) ∧
      (((geomPtAt x0).stalkF Λ).map (cokernel.π (Injective.ι N))).hom m = y := by
  set ρQ := galRep Λ (cokernel (Injective.ι N)) x0
  set ρI := galRep Λ (Injective.under N) x0
  set ρN := galRep Λ N x0
  set ι := (((geomPtAt x0).stalkF Λ).map (Injective.ι N)).hom
  set π := (((geomPtAt x0).stalkF Λ).map (cokernel.π (Injective.ι N))).hom
  have hP := injPres_shortExact N
  have hinj : Function.Injective ι :=
    (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ _).1 hP.mono_f x0)
  have hsurj : Function.Surjective π :=
    (ModuleCat.epi_iff_surjective _).1 ((epi_iff_stalk Λ _).1 hP.epi_g x0)
  have hex : LinearMap.ker π ≤ LinearMap.range ι := by
    have := (exact_iff_stalk Λ _).1 hP.exact x0
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at this
    exact this
  have hπι : ∀ z, π (ι z) = 0 := fun z => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← CategoryTheory.Functor.map_comp, cokernel.condition,
      CategoryTheory.Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hιeq : ∀ g z, ι (ρN g z) = ρI g (ι z) := fun g z =>
    LinearMap.congr_fun (galRep_natural Λ (Injective.ι N) x0 g) z
  have hπeq : ∀ g z, π (ρI g z) = ρQ g (π z) := fun g z =>
    LinearMap.congr_fun (galRep_natural Λ (cokernel.π (Injective.ι N)) x0 g) z
  obtain ⟨m0, hm0⟩ := hsurj y
  have hmem : ∀ s : H, ∃ z, ι z = ρI s m0 - m0 := fun s =>
    LinearMap.mem_range.1 (hex (LinearMap.mem_ker.2 (by rw [map_sub, hπeq, hm0, hy s s.2, sub_self])))
  choose c hc using hmem
  have hcl : IsLocallyConstant c := by
    refine IsLocallyConstant.desc c ι ?_ hinj
    have : (⇑ι ∘ c) = fun s : H => ρI s m0 - m0 := funext hc
    rw [this]
    exact (((galRep_isDiscrete x0 (Injective.under N)).lc_orbit m0).comp_continuous
      continuous_subtype_val).comp (· - m0)
  have hcc : IsCocycle (ρN.comp H.subtype) c := by
    intro g h
    apply hinj
    show ι (c (g * h)) = ι (c g + ρN g (c h))
    rw [map_add, hιeq, hc, hc, hc, Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub]
    abel
  obtain ⟨n, hn⟩ := hN c hcc hcl
  refine ⟨m0 - ι n, fun s hs => ?_, by rw [map_sub, hm0, hπι, sub_zero]⟩
  have h1 : ι (c ⟨s, hs⟩) = ρI s m0 - m0 := hc ⟨s, hs⟩
  rw [hn ⟨s, hs⟩, map_sub, hιeq] at h1
  try dsimp only at h1
  have h2 : ρI s (ι n) = ι n + (ρI s m0 - m0) := by
    rw [← h1]
    abel
  rw [map_sub, h2]
  abel

end RamanujanPetersson.EtCompact.PtSub

end

end

-- ===== S4.Def_RP_EtCompact_FibMk =====
section

/-!
# S4-EtCompact, B1b: fibre points from embeddings, and finite fixing sets

`A` a domain, `g = gen A`, `x0`, `Ω = κ(x0)^sep` (an `A`-algebra), `B` étale over `A`.

* **`fibOf ψ : Fib A B`** for an `A`-algebra map `ψ : B →ₐ[A] Ω` (the lift `Spec Ω → Spec B ×_U Y`),
  `phi_fibOf`, **`phiB_fibOf`**: `φ_(fibOf ψ) = ψ`;
* **`fib_ext`**: fibre points with the same `φ` are equal;
* **`exists_fin_fix`**: every stalk element is fixed by all `σ` fixing some finite `T ⊆ κ(x)^sep` pointwise.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.FibMk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT

section Fin

variable (Λ : Type) [CommRing Λ] {X : Scheme.{0}}

/-- **Finite fixing sets**: a stalk element is fixed by every `σ` fixing a finite set `T` pointwise. -/
theorem exists_fin_fix (F : EtSh Λ X) (x : X) (m : stalk Λ F x) :
    ∃ T : Finset (SeparableClosure (X.residueField x)),
      ∀ σ : Gal x, (∀ t ∈ T, σ t = t) → galRep Λ F x σ m = m := by
  classical
  obtain ⟨H, hH, hfix⟩ := exists_open_fix Λ F x m
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff (X.residueField x)
    (SeparableClosure (X.residueField x)) (H : Set (Gal x))).1 (hH.mem_nhds H.one_mem)
  let b := Module.finBasis (X.residueField x) E
  refine ⟨Finset.univ.image (fun i => (b i : SeparableClosure (X.residueField x))), fun σ hσ => hfix σ (hsub ?_)⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have key : σ.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact LinearMap.congr_fun key ⟨y, hy⟩

end Fin

end RamanujanPetersson.EtCompact.FibMk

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

theorem germ_galAct (F : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))))
    (τ : Gal (x0 A)) {W : (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))).Etale}
    (a : (geomPtAt (x0 A)).point.fiber.obj W) (z : F.obj.obj (op W)) :
    galRep Λ F (x0 A) τ (((geomPtAt (x0 A)).point.toPresheafFiber W a F.obj).hom z) =
      ((geomPtAt (x0 A)).point.toPresheafFiber W ((galAct (x0 A) τ).app W a) F.obj).hom z := by
  rw [galRep_apply]
  exact GeomPt.stalkAut_toPresheafFiber (geomPtAt (x0 A)) Λ _ _ F W a z

end RamanujanPetersson.EtCompact.GenStalk

end

end

-- ===== S4.Def_RP_EtCompact_GenUnit =====
section

/-!
# S4-EtCompact, D1: the unit `F ⟶ g_* g^* F` is an isomorphism at the generic point

`A` an integrally closed domain, `g = gen A : Y = Spec κ(η) ⟶ U = Spec A`, `x̄0 = geomPtAt x0`,
`Ψ = comapPt g x̄0`.

* `eq_zero_of_germ_std`: a section over `g^*(Spec S)` (`S ⊆ Ω` standard étale with one generic prime) whose germ at
  `fibOf S` vanishes is zero (one Galois orbit on the fibre);
* **`pushFib_injective`**: the base-change map `ρ_M : (g_* M)_Ψ ⟶ M_x̄0` is injective (spread a vanishing
  neighbourhood out over `A` with `StdSub.exists_sub`);
* **`isIso_stalk_unit`**: `(η_F)_Ψ` is an isomorphism (`comapIso_hom_app`: `β_F = (η_F)_Ψ ≫ ρ_{g^*F}`);
* `isZero_stalk_kernel_unit`, `isZero_stalk_cokernel_unit`: kernel and cokernel of `η_F` vanish at `η`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenUnit

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT
  RamanujanPetersson.EtCompact.FibMk

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- A section over `g^*(Spec S)` with one generic prime whose germ at `fibOf S` vanishes is zero. -/
theorem eq_zero_of_germ_std (M : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))))
    (S : Subalgebra A (SeparableClosure (κ0 A))) [Algebra.Etale A S]
    (huniq : ∀ P : Ideal S, P.comap (algebraMap A S) = ⊥ → P = ⊥)
    (z : M.obj.obj (op ((etPull (gen A)).obj (specEt A S))))
    (hz : ((geomPtAt (x0 A)).point.toPresheafFiber _ (fibOf S.val) M.obj).hom z = 0) : z = 0 := by
  have : Subsingleton ((etPull (gen A)).obj (specEt A S)).left :=
    Chart.subsingleton_pull fun P₁ P₂ h₁ h₂ => PrimeSpectrum.ext ((huniq _ h₁).trans (huniq _ h₂).symm)
  refine Cech.eq_zero_of_germs M z fun x a' => ?_
  have hx : x = x0 A := Subsingleton.elim _ _
  subst hx
  obtain ⟨τ, hτ⟩ := FibPt.exists_galAct_eq (x0 A) (fibOf S.val) a'
  rw [← hτ, ← GenStalk.germ_galAct M τ (fibOf S.val) z, hz]
  exact (galRep Λ M (x0 A) τ).map_zero

/-- **The base-change map `(g_* M)_Ψ ⟶ M_x̄0` is injective.** -/
theorem pushFib_injective (M : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) :
    Function.Injective (pushFib Λ (gen A) (geomPtAt (x0 A)) M).hom := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨W, a, q, rfl⟩ := GrothendieckTopology.Point.toPresheafFiber_jointly_surjective (A := ModuleCat.{0} Λ)
    (comapPt (gen A) (geomPtAt (x0 A))) (P := ((push (gen A) Λ).obj M).obj) y
  let a₀ : (geomPtAt (x0 A)).point.fiber.obj ((etPull (gen A)).obj W) := a
  have h0 : ((geomPtAt (x0 A)).point.toPresheafFiber ((etPull (gen A)).obj W) a₀ M.obj).hom q = 0 := by
    have e := congrArg (fun φ => φ.hom q) (germ_pushFib Λ (gen A) (geomPtAt (x0 A)) M W a)
    exact e.symm.trans hy
  obtain ⟨R, _, _, _, Fm, r, hr⟩ := Supp.exists_affine A W (pullback.fst W.hom (gen A) (Cech.fpt (x0 A) a₀))
  obtain ⟨t, ht⟩ := etPull_exists_preimage (gen A) Fm r (Cech.fpt (x0 A) a₀) hr
  obtain ⟨aR, haR, -⟩ := Cech.exists_lift_fib ((etPull (gen A)).map Fm) (x0 A) a₀ t ht
  let qR : M.obj.obj (op ((etPull (gen A)).obj (specEt A R))) :=
    (M.obj.map ((etPull (gen A)).map Fm).op).hom q
  have hR0 : ((geomPtAt (x0 A)).point.toPresheafFiber _ aR M.obj).hom qR = 0 := by
    rw [Cech.germ_map M ((etPull (gen A)).map Fm) (x0 A) aR q, haR]
    exact h0
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := A) (A := R)
  let φ := phiB A aR
  obtain ⟨S, hSet, hTS, huniq⟩ := StdSub.exists_sub (A := A) (κ0 A) (G.image φ)
  have hφS : ∀ c, φ c ∈ S := by
    have hle : Algebra.adjoin A (G : Set R) ≤ S.comap φ :=
      Algebra.adjoin_le fun g hg => hTS _ (Finset.mem_image_of_mem _ hg)
    intro c
    have hc : c ∈ Algebra.adjoin A (G : Set R) := by
      rw [hG]
      exact Algebra.mem_top
    exact hle hc
  let ψ : R →ₐ[A] S := φ.codRestrict S hφS
  have hfb : fmap A ψ (fibOf S.val) = aR := fib_ext fun c => by
    rw [← phiB_map, phiB_fibOf]
    rfl
  let qS := (M.obj.map ((etPull (gen A)).map (specEtMap ψ)).op).hom qR
  have hS0 : ((geomPtAt (x0 A)).point.toPresheafFiber _ (fibOf S.val) M.obj).hom qS = 0 := by
    have hw := congrArg (fun φ => φ.hom qR) (GrothendieckTopology.Point.toPresheafFiber_w
      (Φ := (geomPtAt (x0 A)).point) ((etPull (gen A)).map (specEtMap ψ)) (fibOf S.val) M.obj)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
    refine hw.trans (Eq.trans ?_ hR0)
    rw [← hfb]
    rfl
  have hqS : qS = 0 := eq_zero_of_germ_std M S huniq qS hS0
  have h2 := congrArg (fun φ => φ.hom qR) (GrothendieckTopology.Point.toPresheafFiber_w
    (Φ := comapPt (gen A) (geomPtAt (x0 A))) (specEtMap ψ) (fibOf S.val) ((push (gen A) Λ).obj M).obj)
  have h3 := congrArg (fun φ => φ.hom q) (GrothendieckTopology.Point.toPresheafFiber_w
    (Φ := comapPt (gen A) (geomPtAt (x0 A))) Fm aR ((push (gen A) Λ).obj M).obj)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2 h3
  have hfb' : (comapPt (gen A) (geomPtAt (x0 A))).fiber.map (specEtMap ψ) (fibOf S.val) = aR := hfb
  have haR' : (comapPt (gen A) (geomPtAt (x0 A))).fiber.map Fm aR = a := haR
  rw [hfb'] at h2
  rw [haR'] at h3
  rw [← h3]
  refine h2.symm.trans ?_
  exact (congrArg (fun z : M.obj.obj (op ((etPull (gen A)).obj (specEt A S))) =>
    ((comapPt (gen A) (geomPtAt (x0 A))).toPresheafFiber (specEt A S) (fibOf S.val)
      ((push (gen A) Λ).obj M).obj).hom z) hqS).trans (map_zero _)

/-- **`(η_F)_Ψ` is an isomorphism.** -/
theorem isIso_stalk_unit (F : EtSh Λ (Spec (CommRingCat.of A))) :
    IsIso ((comapPt (gen A) (geomPtAt (x0 A))).sheafFiber.map ((pullAdj (gen A) Λ).unit.app F)) := by
  have hβ := comapIso_hom_app Λ (gen A) (geomPtAt (x0 A)) F
  have hm : Mono (pushFib Λ (gen A) (geomPtAt (x0 A)) ((pull (gen A) Λ).obj F)) :=
    (ModuleCat.mono_iff_injective _).2 (pushFib_injective _)
  have hi : IsIso ((comapPt (gen A) (geomPtAt (x0 A))).sheafFiber.map ((pullAdj (gen A) Λ).unit.app F) ≫
      pushFib Λ (gen A) (geomPtAt (x0 A)) ((pull (gen A) Λ).obj F)) := by
    rw [← hβ]
    infer_instance
  have : Epi (pushFib Λ (gen A) (geomPtAt (x0 A)) ((pull (gen A) Λ).obj F)) :=
    epi_of_epi ((comapPt (gen A) (geomPtAt (x0 A))).sheafFiber.map ((pullAdj (gen A) Λ).unit.app F)) _
  have : IsIso (pushFib Λ (gen A) (geomPtAt (x0 A)) ((pull (gen A) Λ).obj F)) := isIso_of_mono_of_epi _
  exact IsIso.of_isIso_comp_right _ (pushFib Λ (gen A) (geomPtAt (x0 A)) ((pull (gen A) Λ).obj F))

/-- The kernel of `η_F` vanishes at `η`. -/
theorem isZero_stalk_kernel_unit (F : EtSh Λ (Spec (CommRingCat.of A))) :
    IsZero (stalk Λ (kernel ((pullAdj (gen A) Λ).unit.app F)) (GenBr.genPt A)) := by
  have := isIso_stalk_unit (Λ := Λ) F
  have hm := mono_genPt ((pullAdj (gen A) Λ).unit.app F) inferInstance
  have : Mono (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((pullAdj (gen A) Λ).unit.app F)) := hm
  exact (isZero_kernel_of_mono (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((pullAdj (gen A) Λ).unit.app F))).of_iso
    (PreservesKernel.iso ((geomPtAt (GenBr.genPt A)).stalkF Λ) ((pullAdj (gen A) Λ).unit.app F))

/-- The cokernel of `η_F` vanishes at `η`. -/
theorem isZero_stalk_cokernel_unit (F : EtSh Λ (Spec (CommRingCat.of A))) :
    IsZero (stalk Λ (cokernel ((pullAdj (gen A) Λ).unit.app F)) (GenBr.genPt A)) := by
  have := isIso_stalk_unit (Λ := Λ) F
  exact GPtIso.isZero_stalk_cokernel _ inferInstance

end RamanujanPetersson.EtCompact.GenUnit

end

end

-- ===== S4.Def_RP_EtCompact_CurveAll =====
section

/-!
# S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`

* `s1`, `s2`, **`ext_eq_zero_of_map`**: for `φ : F ⟶ G` with `Ext^(n+2)(A, ker φ) = Ext^(n+1)(A, coker φ) =
  Ext^(n+2)(A, G) = 0`, `Ext^(n+2)(A, F) = 0` (`0 → ker φ → F → im φ → 0`, `0 → im φ → G → coker φ → 0`);
* **`affine_H_add_three_eq_zero_all`**: `H^(n+3)(Spec A, F) = 0` for EVERY `F` (`A` noetherian integrally closed of
  dimension `≤ 1`, `H²(η, -) = 0`, `R²g_* = 0`, Galois-trivial closed points): `u = η_F : F ⟶ g_* g^* F` has kernel
  and cokernel supported on closed points (`GenUnit`), which are acyclic (`Cech.H_eq_zero_of_closed`);
* **`A1.H_add_three_eq_zero_all`**, **`Gm.H_add_three_eq_zero_all`** (`k = k̄`, `ℓ ≠ char k`, `ℓ^m Λ = 0`);
* **`P1.H_add_four_eq_zero_all`**: `H^(n+4)(P¹, G) = 0` for every `G` (Mayer-Vietoris).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen
  RamanujanPetersson.EtCompact.GenFrac

universe u

section Devissage

universe w v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {F G : C} (φ : F ⟶ G)

/-- **Dévissage along `φ : F ⟶ G`.** -/
theorem ext_eq_zero_of_map (A : C) (n : ℕ) (hK : ∀ e : Abelian.Ext A (kernel φ) (n + 2), e = 0)
    (hC : ∀ e : Abelian.Ext A (cokernel φ) (n + 1), e = 0) (hG : ∀ e : Abelian.Ext A G (n + 2), e = 0)
    (e : Abelian.Ext A F (n + 2)) : e = 0 := by
  have e1 : (s1 φ).g ≫ (s2 φ).f = φ := Abelian.image.fac φ
  have h0 : (e.comp (Abelian.Ext.mk₀ (s1 φ).g) (add_zero _)).comp (Abelian.Ext.mk₀ (s2 φ).f) (add_zero _) = 0 := by
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, e1]
    exact hG _
  have hy : e.comp (Abelian.Ext.mk₀ (s1 φ).g) (add_zero _) = 0 := by
    obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₁ _ (s2_shortExact φ)
      (e.comp (Abelian.Ext.mk₀ (s1 φ).g) (add_zero _)) h0 (show n + 1 + 1 = n + 2 from rfl)
    rw [← hz, hC z, Abelian.Ext.zero_comp]
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₂ _ (s1_shortExact φ) e hy
  rw [← hx, hK x, Abelian.Ext.zero_comp]

end Devissage

section Curves

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end


