-- Prove2me | Definitions.hex_8a.hex_b5.Def_RPLib_FX_EtArtinVan_014
-- name    : RPLib_FX_EtArtinVan_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:04:49.154944+00:00
-- url     : https://prove2.me/theorems/8ab5cabf-ae3d-5258-8208-179852ff835a
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 014
-- statement:
--   File 014 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
--   * `S4.Def_RP_EtSheaves_SpecEq`: S4-EtSheaves, part 30: Galois descent over a field
--   * `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
--   * `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
--   * `S4.Def_RP_EtSheaves_ConstFix`: S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially
--   * `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
--   * `S4.Def_RP_EtSheaves_Plumb`: S4-EtSheaves, O10c part 4: from `IsLisse` to a standard etale chart
--   * `S4.Def_RP_EtSheaves_InertiaLift2`: S4-EtSheaves, O10c part 2d: the inertia lift
--   * `S4.Def_RP_EtSheaves_UnramMain`: S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_KCe`: S4-EtCompact, part 53: the Kummer condition for elements (F7b of plan v5)
--   * `S4.Def_RP_EtSheaves_SpecEs`: S4-EtSheaves, part 32: every discrete Galois module is the stalk of a sheaf over a field
--   * `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
--   * `S4.Def_RP_EtCompact_SuppFin`: S4-EtCompact: supports of sections of sheaves supported on closed points (O8c (B), file C6b)
--   * `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
--   * `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
--   * `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
--   * `S4.Def_RP_EtCompact_Delta`: S4-EtCompact: sections with prescribed germs over a closed point (O8c (B), file C6c2)
--   * `S4.Def_RP_EtCompact_CechFin`: S4-EtCompact: sheaves supported on closed points are Cech-exact (O8c (B), file C6d)
--   * `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_f4.hex_8b.Def_RPLib_FX_EtArtinVan_012

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 014

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
* `S4.Def_RP_EtSheaves_SpecEq`: S4-EtSheaves, part 30: Galois descent over a field
* `S4.Def_RP_EtSheaves_SpecHom`: S4-EtSheaves, part 31: morphisms of sheaves over a field are equivariant stalk maps
* `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
* `S4.Def_RP_EtSheaves_ConstFix`: S4-EtSheaves, O10c part 3: Galois elements fixing a trivialising lift act trivially
* `S4.Def_RP_EtSheaves_FullAbs`: S4-EtSheaves, O10f part c2: fullness of the generic fibre functor (abstract form)
* `S4.Def_RP_EtSheaves_Plumb`: S4-EtSheaves, O10c part 4: from `IsLisse` to a standard etale chart
* `S4.Def_RP_EtSheaves_InertiaLift2`: S4-EtSheaves, O10c part 2d: the inertia lift
* `S4.Def_RP_EtSheaves_UnramMain`: S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified
* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_KCe`: S4-EtCompact, part 53: the Kummer condition for elements (F7b of plan v5)
* `S4.Def_RP_EtSheaves_SpecEs`: S4-EtSheaves, part 32: every discrete Galois module is the stalk of a sheaf over a field
* `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
* `S4.Def_RP_EtCompact_SuppFin`: S4-EtCompact: supports of sections of sheaves supported on closed points (O8c (B), file C6b)
* `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
* `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
* `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
* `S4.Def_RP_EtCompact_Delta`: S4-EtCompact: sections with prescribed germs over a closed point (O8c (B), file C6c2)
* `S4.Def_RP_EtCompact_CechFin`: S4-EtCompact: sheaves supported on closed points are Cech-exact (O8c (B), file C6d)
* `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
-/

set_option autoImplicit false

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

/-- `H^n(X, -)` respects isomorphisms. -/
def Hiso {X : Scheme.{u}} {F G : EtSh Λ X} (e : F ≅ G) (n : ℕ) : H Λ F n ≃+ H Λ G n :=
  extIsoRight _ e n

section Closed

end Closed

section Open

end Open

end RamanujanPetersson.EtCompact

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

variable {M : Type u} [AddCommGroup M] [Module Λ M] (ρ : Gal x0 → (M →ₗ[Λ] M))

/-- **Over a field, evaluation on the stalk of the sheaf of equivariant maps is injective.** -/
theorem evG_injective : Function.Injective (evG (geomPtAt x0).point (galAct x0) Λ ρ).hom := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  obtain ⟨U, a, β, rfl⟩ := (geomPtAt x0).point.toPresheafFiber_jointly_surjective
    (P := skyPre (geomPtAt x0).point (galAct x0) Λ ρ) w
  have hw' : β.1 a = 0 := (evG_germ _ _ Λ ρ U a β).symm.trans hw
  obtain ⟨V, g, b, hb, htr⟩ := exists_nbhd x0 U a
  have hz : ((skyPre (geomPtAt x0).point (galAct x0) Λ ρ).map g.op).hom β = 0 := by
    apply Subtype.ext
    funext b'
    obtain ⟨σ, rfl⟩ := htr b'
    change β.1 ((geomPtAt x0).point.fiber.map g ((galAct x0 σ).app V b)) = 0
    rw [← NatTrans.naturality_apply, hb, (mem_eqSub _ _ _ _ _).1 β.2 σ a, hw', map_zero]
  rw [← hb, ← (geomPtAt x0).point.toPresheafFiber_w g b]
  change ((geomPtAt x0).point.toPresheafFiber V b (skyPre (geomPtAt x0).point (galAct x0) Λ ρ)).hom
    (((skyPre (geomPtAt x0).point (galAct x0) Λ ρ).map g.op).hom β) = 0
  rw [hz, map_zero]

end Ev

variable (F : EtSh Λ X)

/-- `σ ∈ Gal(Ω/κ(x))` moves germs along `galAct`. -/
theorem galRep_germ (x : X) (σ : Gal x) (U : X.Etale) (a : (geomPtAt x).point.fiber.obj U)
    (z : F.obj.obj (op U)) :
    ((geomPtAt x).point.toPresheafFiber U ((galAct x σ).app U a) F.obj).hom z =
      galRep Λ F x σ (((geomPtAt x).point.toPresheafFiber U a F.obj).hom z) :=
  (GeomPt.stalkAut_toPresheafFiber (geomPtAt x) Λ (galSpec x σ) (galSpec_comp x σ) F U a z).symm

/-- **The Galois descent unit** `F ⟶ skyG(F_x̄)`: a section goes to its (equivariant) germs. -/
def descUnit : F ⟶ skyG (geomPtAt x0).point (galAct x0) Λ (fun σ => galRep Λ F x0 σ) :=
  unitG (geomPtAt x0).point (galAct x0) Λ F (fun σ => galRep Λ F x0 σ) (galRep_germ Λ F x0)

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

omit [IsIso (X.fromSpecResidueField x0)] in
/-- `evG ∘ (descUnit F)_x̄ = id`. -/
theorem descUnit_evG (F : EtSh Λ X) (v : stalk Λ F x0) :
    (evG (geomPtAt x0).point (galAct x0) Λ (fun σ => galRep Λ F x0 σ)).hom
      ((((geomPtAt x0).stalkF Λ).map (descUnit x0 Λ F)).hom v) = v :=
  unitG_evG_apply (geomPtAt x0).point (galAct x0) Λ F (fun σ => galRep Λ F x0 σ) (galRep_germ Λ F x0) v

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

/-- **Kummer condition**: at every fibre point `a`, the germ of `q` lifts to `m ∈ I_x̄` with obstruction
`σ ↦ ∑ i, kchar(β i) σ • e i` on `Stab(a)`, where `β i ^ d = φ_a (u i)`. -/
def KC {d : ℕ} [NeZero d] {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) {k : ℕ} (u : Fin k → Bˣ)
    (e : Fin k → stalk Λ Ns (x0 A)) : Prop :=
  ∀ a : Fib A B, ∃ m : stalk Λ I (x0 A),
    (((geomPtAt (x0 A)).stalkF Λ).map p).hom m =
      ((geomPtAt (x0 A)).point.toPresheafFiber _ a Q.obj).hom q ∧
    ∃ β : Fin k → SeparableClosure (κ0 A), (∀ i, β i ^ d = phiB A a (u i)) ∧
      ∀ σ : Gal (x0 A), (galAct (x0 A) σ).app _ a = a →
        Obs.obs (galRep Λ I (x0 A)) (((geomPtAt (x0 A)).stalkF Λ).map ι).hom m σ =
          ∑ i, (dlog hζ (σ (β i) / β i)).val • e i

end Sheaves

end RamanujanPetersson.EtCompact.LT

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

/-- **HEADLINE (O10c, F3)**: if `g^* F` is constant and `σ ∈ Gal(κ(x)^sep/κ(x))` fixes a lift
`l : Spec κ(x)^sep ⟶ Y` of the geometric point `x̄`, then `σ` acts trivially on `F_x̄`. -/
theorem galRep_eq_id_of_triv (F : EtSh Λ X) (x : X) (M : ModuleCat.{u} Λ)
    (e : (pull g Λ).obj F ≅ constSh Λ Y M)
    (l : Spec (CommRingCat.of (SeparableClosure (X.residueField x))) ⟶ Y) (hl : l ≫ g = (geomPtAt x).pt)
    (σ : Gal x) (hσ : galSpec x σ ≫ l = l) :
    galRep Λ F x σ = LinearMap.id :=
  stalkAut_eq_id_of_lift g F M e (geomPtAt x) l hl (galSpec x σ) (galSpec_comp x σ) hσ

/-- **HEADLINE (O10c, F3), etale-neighbourhood form**: the same for `U : X.Etale` with `F|_U ≅ M_U`. -/
theorem galRep_eq_id_of_etale (F : EtSh Λ X) (x : X) (U : X.Etale) (M : ModuleCat.{u} Λ)
    (e : (pull U.hom Λ).obj F ≅ constSh Λ U.left M)
    (l : Spec (CommRingCat.of (SeparableClosure (X.residueField x))) ⟶ U.left)
    (hl : l ≫ U.hom = (geomPtAt x).pt) (σ : Gal x) (hσ : galSpec x σ ≫ l = l) :
    galRep Λ F x σ = LinearMap.id := by
  have : Etale U.hom := U.prop
  exact galRep_eq_id_of_triv U.hom F x M e l hl σ hσ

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

/-- The hypotheses of the fullness theorem. -/
structure Hyp : Prop where
  gen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O
  locConst : IsLocConst Λ G
  chart : HChart x0 G
  equiv : ∀ (σ : Gal x0) (v : stalk Λ F x0), f (galRep Λ F x0 σ v) = galRep Λ G x0 σ (f v)

end FullAbs

end RamanujanPetersson.EtSheaves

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

attribute [local instance] genAlgA

/-- **HEADLINE (O10c, F4)**: a lisse `F` on `Spec A` has, over every prime `P`, a standard etale chart
`A → R'` with a prime `u` over `P`, such that any `σ` fixing an `A`-point `ψ : R' → κ(η)^sep` acts trivially on
`F_η̄`. -/
theorem exists_chart {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F)
    (P : PrimeSpectrum A) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra A R') (_ : StandardEtalePresentation A R') (u : Ideal R'),
      u.IsPrime ∧ u.comap (algebraMap A R') = P.asIdeal ∧
      ∀ (ψ : R' →ₐ[A] SeparableClosure (genField A)) (σ : Gal (genPt A)), (∀ r, σ (ψ r) = ψ r) →
        galRep Λ F (genPt A) σ = LinearMap.id := by
  obtain ⟨U, v, hv, M, -, ⟨e⟩⟩ := hF P
  obtain ⟨_, ⟨V, hV, rfl⟩, hvV, -⟩ :=
    U.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v) isOpen_univ
  have hV' : IsAffineOpen V := hV
  have : Etale U.hom := U.prop
  let φ : CommRingCat.of A ⟶ Γ(U.left, V) := Spec.preimage (hV'.fromSpec ≫ U.hom)
  have hφ : hV'.fromSpec ≫ U.hom = Spec.map φ := (Spec.map_preimage _).symm
  have hφe : φ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), ← hφ]
    infer_instance
  let _ : Algebra A Γ(U.left, V) := φ.hom.toAlgebra
  have : Algebra.Etale A Γ(U.left, V) := hφe
  let w : PrimeSpectrum Γ(U.left, V) := hV'.primeIdealOf ⟨v, hvV⟩
  have hw : hV'.fromSpec w = v := hV'.fromSpec_primeIdealOf ⟨v, hvV⟩
  have : w.asIdeal.IsPrime := w.isPrime
  have : Algebra.IsEtaleAt A w.asIdeal :=
    Algebra.FormallyEtale.comp A Γ(U.left, V) (Localization.AtPrime w.asIdeal)
  obtain ⟨f, hfw, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) w.asIdeal
  have hdisj : Disjoint (Submonoid.powers f : Set Γ(U.left, V)) w.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hfw
  have hPw : (Spec.map φ) w = P := by
    rw [← hφ]
    change U.hom (hV'.fromSpec w) = P
    rw [hw, hv]
  refine ⟨Localization.Away f, inferInstance, inferInstance, hstd.nonempty_standardEtalePresentation.some,
    w.asIdeal.map (algebraMap Γ(U.left, V) (Localization.Away f)),
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) _ w.asIdeal w.isPrime hdisj, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_eq A Γ(U.left, V) (Localization.Away f), ← Ideal.comap_comap]
    have h1 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) (Localization.Away f)
      w.isPrime hdisj
    rw [Ideal.under] at h1
    rw [h1, ← hPw]
    rfl
  · intro ψ σ hσ
    have hl : (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(U.left, V) (Localization.Away f))) ≫ hV'.fromSpec) ≫
          U.hom = (geomPtAt (genPt A)).pt := by
      rw [Category.assoc, Category.assoc, hφ, ← Spec.map_comp, ← Spec.map_comp, ← spec_algebraMap A]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
      change ψ (algebraMap Γ(U.left, V) (Localization.Away f) (algebraMap A Γ(U.left, V) a)) = _
      rw [← IsScalarTower.algebraMap_apply A Γ(U.left, V) (Localization.Away f)]
      exact ψ.commutes a
    refine galRep_eq_id_of_etale F (genPt A) U M e _ hl σ ?_
    rw [galSpec, ← Category.assoc, ← Spec.map_comp]
    refine congrArg (· ≫ _) (congrArg Spec.map ?_)
    exact CommRingCat.hom_ext (RingHom.ext fun r => hσ r)

end RamanujanPetersson.EtSheaves.Plumb

end

end

-- ===== S4.Def_RP_EtSheaves_InertiaLift2 =====
section

/-!
# S4-EtSheaves, O10c part 2d: the inertia lift

HEADLINE `exists_inertia_lift`: let `τ ∈ Gal(L/K)` act on `B` (`Frac B = L`, `B` integrally closed)
through `τB` with `τB b - b ∈ Q` for all `b` (inertia at `Q`), and let `R'` be standard etale over `A`
with a prime `u` over `Q ∩ A`. Then for any separably closed `Ω` normal over `K` there are
`ψ : R' →ₐ[A] Ω`, `ι : L →ₐ[K] Ω` and `τ' ∈ Aut(Ω/K)` with `τ' ∘ ψ = ψ` and `τ' ∘ ι = ι ∘ τ`.
-/

set_option autoImplicit false

open Polynomial TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves.InertiaLift

variable {A K L B R' : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
  [CommRing R'] [Algebra A R']

/-- HEADLINE (O10c F2): an inertia element at `Q` lifts to `Aut(Ω/K)` fixing an `Ω`-point of `R'`. -/
theorem exists_inertia_lift [Algebra.IsSeparable K L] [IsIntegrallyClosed B]
    (P0 : StandardEtalePresentation A R') (τ : L ≃ₐ[K] L) (τB : B ≃ₐ[A] B)
    (hτB : ∀ b, algebraMap B L (τB b) = τ (algebraMap B L b)) (Q : Ideal B) [Q.IsPrime]
    (hτ : ∀ b, τB b - b ∈ Q) (u : Ideal R') [u.IsPrime]
    (hu : u.comap (algebraMap A R') = Q.comap (algebraMap A B))
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsSepClosed Ω]
    [Normal K Ω] :
    ∃ ψ : R' →ₐ[A] Ω, ∃ ι : L →ₐ[K] Ω, ∃ τ' : Ω ≃ₐ[K] Ω,
      (∀ r, τ' (ψ r) = ψ r) ∧ ∀ l, τ' (ι l) = ι (τ l) := by
  obtain ⟨𝔮, h𝔮p, h𝔮⟩ := FibreNe.exists_prime_tmul Q u hu
  haveI := h𝔮p
  obtain ⟨𝔭, h𝔭p, -, h0, hfix⟩ := InertiaFix.exists_fixed_prime P0 τB Q hτ 𝔮 h𝔮
  haveI := h𝔭p
  exact exists_lift P0 τ τB hτB 𝔭 h0 hfix Ω

end RamanujanPetersson.EtSheaves.InertiaLift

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

attribute [local instance] genAlg genAlgSep genTower Plumb.genAlgA

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

attribute [local instance] tower isGaloisK

variable {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))

/-- The fixed field of the kernel of the generic Galois representation. -/
def L0 : IntermediateField (genField A) (SeparableClosure (genField A)) :=
  IntermediateField.fixedField (galRep Λ F (genPt A)).ker

end RamanujanPetersson.EtSheaves.UnramMain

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

/-- The Galois action on the stalks of the constant sheaf `Λ_X` is trivial. -/
theorem galRep_unitSh (x : X) (σ : Gal x) : galRep Λ (unitSh Λ X) x σ = LinearMap.id :=
  galRep_eq_id_of_triv (𝟙 X) (unitSh Λ X) x (ModuleCat.of Λ Λ) (pullConst Λ (𝟙 X) _) (geomPtAt x).pt
    (Category.comp_id _) σ (galSpec_comp x σ)

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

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

/-- The Kummer condition at one fibre point `a`, for elements `u i ∈ B`. -/
def KCAt {d : ℕ} [NeZero d] {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) {k : ℕ} (u : Fin k → B)
    (e : Fin k → stalk Λ Ns (x0 A)) (a : Fib A B) : Prop :=
  ∃ m : stalk Λ I (x0 A),
    (((geomPtAt (x0 A)).stalkF Λ).map p).hom m =
      ((geomPtAt (x0 A)).point.toPresheafFiber _ a Q.obj).hom q ∧
    ∃ β : Fin k → SeparableClosure (κ0 A), (∀ i, β i ^ d = phiB A a (u i)) ∧
      ∀ σ : Gal (x0 A), (galAct (x0 A) σ).app _ a = a →
        Obs.obs (galRep Λ I (x0 A)) (((geomPtAt (x0 A)).stalkF Λ).map ι).hom m σ =
          ∑ i, (dlog hζ (σ (β i) / β i)).val • e i

/-- The Kummer condition for elements: at every fibre point. -/
def KCe {d : ℕ} [NeZero d] {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) {k : ℕ} (u : Fin k → B)
    (e : Fin k → stalk Λ Ns (x0 A)) : Prop :=
  ∀ a : Fib A B, KCAt A ι p hζ q u e a

theorem kc_iff {d : ℕ} [NeZero d] {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) {k : ℕ} (u : Fin k → Bˣ)
    (e : Fin k → stalk Λ Ns (x0 A)) : KC A ι p hζ B q u e ↔ KCe A ι p hζ q (fun i => (u i : B)) e :=
  Iff.rfl

variable {A ι p}

/-- Restriction of the pointwise condition along `B →ₐ[A] B'`. -/
theorem kcat_map {d : ℕ} [NeZero d] {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    {B B' : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B] [CommRing B'] [Algebra A B']
    [Algebra.Etale A B'] (h : B →ₐ[A] B')
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) {k : ℕ} (u : Fin k → B)
    (e : Fin k → stalk Λ Ns (x0 A)) (a' : Fib A B') (hkc : KCAt A ι p hζ q u e (fmap A h a')) :
    KCAt A ι p hζ ((Q.obj.map ((etPull (gen A)).map (specEtMap h)).op).hom q) (fun i => h (u i)) e a' := by
  obtain ⟨m, hm, β, hβ, hobs⟩ := hkc
  refine ⟨m, ?_, β, fun i => ?_, fun σ hσ => ?_⟩
  · have hw := congrArg (fun φ => φ.hom q) (GrothendieckTopology.Point.toPresheafFiber_w
      (Φ := (geomPtAt (x0 A)).point) ((etPull (gen A)).map (specEtMap h)) a' Q.obj)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
    exact hm.trans hw.symm
  · rw [hβ i]
    exact (phiB_map A h a' (u i)).symm
  · have hσ' : (galAct (x0 A) σ).app _ (fmap A h a') = fmap A h a' := by
      rw [galAct_fmap, hσ]
    exact hobs σ hσ'

theorem kce_map {d : ℕ} [NeZero d] {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    {B B' : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B] [CommRing B'] [Algebra A B']
    [Algebra.Etale A B'] (h : B →ₐ[A] B')
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) {k : ℕ} (u : Fin k → B)
    (e : Fin k → stalk Λ Ns (x0 A)) (hkc : KCe A ι p hζ q u e) :
    KCe A ι p hζ ((Q.obj.map ((etPull (gen A)).map (specEtMap h)).op).hom q) (fun i => h (u i)) e :=
  fun a' => kcat_map hζ h q u e a' (hkc (fmap A h a'))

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

omit [IsIso (X.fromSpecResidueField x0)] in
/-- Evaluation intertwines the Galois action on the stalk of `skyG(M)` with `ρ`. -/
theorem evG_galRep (σ : Gal x0)
    (v : stalk Λ (skyG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ)) x0) :
    (evG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ)).hom
      (galRep Λ (skyG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ)) x0 σ v) =
        ρ σ ((evG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ)).hom v) := by
  obtain ⟨U, a, γ, rfl⟩ := (geomPtAt x0).point.toPresheafFiber_jointly_surjective
    (P := (skyG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ)).obj) v
  refine (congrArg (evG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ)).hom
    (galRep_germ Λ (skyG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ)) x0 σ U a γ).symm).trans ?_
  refine (evG_germ _ _ Λ _ U _ γ).trans ?_
  refine ((mem_eqSub _ _ Λ _ _).1 γ.2 σ a).trans ?_
  exact congrArg (ρ σ) (evG_germ _ _ Λ _ U a γ).symm

end RamanujanPetersson.EtSheaves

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

variable (x : X)

/-- **If `Gal x` is trivial, a fibre point is determined by its underlying point.** -/
theorem fiber_eq_of_pt [Subsingleton (Gal x)] {W : X.Etale} (a a' : (geomPtAt x).point.fiber.obj W)
    (h : fpt x a = fpt x a') : a = a' := by
  obtain ⟨τ, hτ⟩ := exists_galAct_eq_of_pt x a a' h
  rw [← hτ, Subsingleton.elim τ 1, galAct_one]

end Fib

section Germ

end Germ

end RamanujanPetersson.EtCompact.Cech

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

/-- With trivial `Gal x`, the fibre of `x̄` over a quasi-compact etale object is finite. -/
theorem finite_fib (x : X) [Subsingleton (Gal x)] (T : X.Etale) [CompactSpace T.left]
    (hx : IsClosed ({x} : Set X)) : Finite ((geomPtAt x).point.fiber.obj T) := by
  have hf := (finite_preimage_closed T x hx).to_subtype
  refine Finite.of_injective (fun a => (⟨fpt x a, fib_over x a⟩ : T.hom ⁻¹' {x})) fun a a' h => ?_
  exact fiber_eq_of_pt x a a' (congrArg Subtype.val h)

end Top

section Supp

end Supp

end RamanujanPetersson.EtCompact.Cech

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

/-- Cocycle-level `H²(Gal x0, F_x̄) = 0`. -/
def PtH2 (F : EtSh Λ X) : Prop :=
  ∀ f : Gal x0 × Gal x0 → stalk Λ F x0, IsLocallyConstant f →
    (∀ g h j : Gal x0, f (g * h, j) + f (g, h) = galRep Λ F x0 g (f (h, j)) + f (g, h * j)) →
    ∃ a : Gal x0 → stalk Λ F x0, IsLocallyConstant a ∧
      ∀ g h : Gal x0, f (g, h) = galRep Λ F x0 g (a h) - a (g * h) + a g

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

/-- `H`-cocycle-level `H²(H, F_x̄) = 0`. -/
def PtH2Sub (H : Subgroup (Gal x0)) (F : EtSh Λ X) : Prop :=
  ∀ f : H × H → stalk Λ F x0, IsLocallyConstant f →
    (∀ g h j : H, f (g * h, j) + f (g, h) = galRep Λ F x0 g (f (h, j)) + f (g, h * j)) →
    ∃ a : H → stalk Λ F x0, IsLocallyConstant a ∧
      ∀ g h : H, f (g, h) = galRep Λ F x0 g (a h) - a (g * h) + a g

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

theorem galRep_mul_apply (F : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))))
    (σ τ : Gal (x0 A)) (m : stalk Λ F (x0 A)) :
    galRep Λ F (x0 A) (σ * τ) m = galRep Λ F (x0 A) σ (galRep Λ F (x0 A) τ m) := by
  rw [map_mul]
  rfl

end RamanujanPetersson.EtCompact.GenStalk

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

/-- **A section with one prescribed germ over a closed point and no other germs.** -/
theorem exists_delta [IsLocallyNoetherian Y] (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y))
    (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y))
    (x : Y) (hx : IsClosed ({x} : Set Y)) {T : Y.Etale} (a : (geomPtAt x).point.fiber.obj T) (m : Mx F x) :
    ∃ s : F.obj.obj (op T), ((geomPtAt x).point.toPresheafFiber T a F.obj).hom s = m ∧
      ∀ (y : Y) (a' : (geomPtAt y).point.fiber.obj T), fpt y a' ≠ fpt x a →
        ((geomPtAt y).point.toPresheafFiber T a' F.obj).hom s = 0 := by
  obtain ⟨W, g, b, z, hb, hz, hz0, hW⟩ := exists_shrink F hF x hx a m
  have hta : g.left (fpt x b) = fpt x a := by rw [← fib_left_map, hb]
  have ht : IsClosed ({fpt x a} : Set T.left) := isClosed_pt _ (by rw [fib_over]; exact hx)
  let U : T.left.Opens := ⟨{fpt x a}ᶜ, ht.isOpen_compl⟩
  have hz1 : ∀ (y : Y) (c : (geomPtAt y).point.fiber.obj W), g.left (fpt y c) ≠ fpt x a →
      ((geomPtAt y).point.toPresheafFiber W c F.obj).hom z = 0 :=
    fun y c hc => hz0 y c fun h => hc (h ▸ hta)
  have hcomp : ∀ {Z V' : Y.Etale} (u : Z ⟶ W) (v : Z ⟶ V') (k : V' ⟶ T), u ≫ g = v ≫ k →
      ∀ (y : Y) (c : (geomPtAt y).point.fiber.obj Z),
        g.left (fpt y ((geomPtAt y).point.fiber.map u c)) = k.left (fpt y ((geomPtAt y).point.fiber.map v c)) := by
    intro Z V' u v k e y c
    have e2 := congrArg (fun φ => fpt y ((geomPtAt y).point.fiber.map φ c)) e
    simp only [Functor.map_comp_apply, fib_left_map] at e2
    exact e2
  have hcov : ∀ p : T.left, (∃ w, g.left w = p) ∨ ∃ v, (opnι T U).left v = p := by
    intro p
    by_cases hp : p = fpt x a
    · exact Or.inl ⟨fpt x b, hta.trans hp.symm⟩
    · exact Or.inr ⟨(⟨p, hp⟩ : U), rfl⟩
  have h11 : ∀ (Z : Y.Etale) (u v : Z ⟶ W), u ≫ g = v ≫ g →
      (F.obj.map u.op).hom z = (F.obj.map v.op).hom z := by
    intro Z u v e
    refine eq_of_germs F _ _ fun y c => ?_
    rw [germ_map, germ_map]
    have e' := hcomp u v g e y c
    by_cases h : g.left (fpt y ((geomPtAt y).point.fiber.map u c)) = fpt x a
    · have hu := hW _ h
      have hv := hW _ (e'.symm.trans h)
      have hy : IsClosed ({y} : Set Y) := by
        rw [← fib_over y ((geomPtAt y).point.fiber.map u c), hu, fib_over]
        exact hx
      have := hG y hy
      rw [fiber_eq_of_pt y _ _ (hu.trans hv.symm)]
    · rw [hz1 y _ h, hz1 y _ fun h' => h (e'.trans h')]
  have h12 : ∀ (Z : Y.Etale) (u : Z ⟶ W) (v : Z ⟶ opn T U), u ≫ g = v ≫ opnι T U →
      (F.obj.map u.op).hom z = (F.obj.map v.op).hom 0 := by
    intro Z u v e
    rw [map_zero]
    refine eq_zero_of_germs F _ fun y c => ?_
    rw [germ_map]
    exact hz1 y _ fun h => opnι_mem T U _ ((hcomp u v (opnι T U) e y c).symm.trans h)
  have h22 : ∀ (Z : Y.Etale) (u v : Z ⟶ opn T U), u ≫ opnι T U = v ≫ opnι T U →
      (F.obj.map u.op).hom (0 : F.obj.obj (op (opn T U))) = (F.obj.map v.op).hom 0 := by
    intro Z u v _
    rw [map_zero, map_zero]
  obtain ⟨s, hs1, hs2⟩ := glue2 F g (opnι T U) hcov z 0 h11 h12 h22
  refine ⟨s, ?_, fun y a' ha' => ?_⟩
  · rw [← hb, ← germ_map, hs1, hz]
  · obtain ⟨c, hc, -⟩ := exists_lift_fib (opnι T U) y a' (⟨fpt y a', ha'⟩ : U) rfl
    rw [← hc, ← germ_map, hs2, map_zero]

/-- **Every section of `x̄_* F_x̄` over a quasi-compact `T` comes from a section of `F` supported over `x`.** -/
theorem exists_ux_eq [IsLocallyNoetherian Y] (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y))
    (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y))
    (x : Y) (hx : IsClosed ({x} : Set Y)) {T : Y.Etale} [CompactSpace T.left]
    (w : ((geomPtAt x).point.skyscraperSheaf (Mx F x)).obj.obj (op T)) :
    ∃ s : F.obj.obj (op T), ((ux F x).hom.app (op T)).hom s = w ∧
      ∀ y : Y, y ≠ x → ((ux F y).hom.app (op T)).hom s = 0 := by
  have := hG x hx
  have := finite_fib x T hx
  haveI := Fintype.ofFinite ((geomPtAt x).point.fiber.obj T)
  choose d hd1 hd2 using fun a : (geomPtAt x).point.fiber.obj T =>
    exists_delta F hF hG x hx a ((Pi.π (fun _ => Mx F x) a).hom w)
  refine ⟨∑ a, d a, pi_ext (ι := (geomPtAt x).point.fiber.obj T) _ _
    fun a => (ux_π_apply F x a _).trans ?_, fun y hy => ?_⟩
  · rw [map_sum]
    refine (Finset.sum_eq_single a (fun a' _ ha' => ?_) fun h => absurd (Finset.mem_univ a) h).trans (hd1 a)
    exact hd2 a' x a fun h => ha' (fiber_eq_of_pt x _ _ h).symm
  · rw [ux_eq_zero_iff]
    intro a'
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => hd2 a y a' fun h => hy ?_
    rw [← fib_over y a', h, fib_over]

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_CechFin =====
section

/-!
# S4-EtCompact: sheaves supported on closed points are Cech-exact (O8c (B), file C6d)

Hypotheses: `Y` locally noetherian, the stalks of `F` vanish at non-closed points (`hF`), `Gal y` is trivial at
closed points (`hG`).
* **`cechExact_of_closed`**: `F` is Cech-exact. A Cech cocycle `c` has finite support over a finite set `Z` of closed
  points; for `y ∈ Z`, `ux y c` is a cocycle of the (exact) Cech complex of the skyscraper `ȳ_* F_ȳ`, hence a
  coboundary `d b'_y`; `b'_y = ux y b_y` with `b_y` supported over `y` (`exists_ux_eq`), and `d (∑ b_y) = c` since
  both sides have the same image under every `ux y` (`eq_of_ux`).
* **`H_eq_zero_of_closed`**: on affine `Y` such sheaves have no higher cohomology (Cartan's lemma).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace AlgebraicTopology Simplicial
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- **Sheaves supported on closed points (with trivial Galois groups there) are Cech-exact.** -/
theorem cechExact_of_closed [IsLocallyNoetherian Y]
    (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y))
    (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y)) : CechExact Λ F := by
  intro V W f hV hW hf n
  refine cech_exactAt_of_elt F f n fun c hc => ?_
  have hA1 : IsAffine (nv f (n + 1)).left := isAffine_cechNerve f (n + 1)
  have hA0 : IsAffine (nv f n).left := isAffine_cechNerve f n
  have hcov := cover_of_surjective f hf
  have hex : ∀ y : Y, ∃ b' : ((geomPtAt y).point.skyscraperSheaf (Mx F y)).obj.obj (op (nv f n)),
      (cd ((geomPtAt y).point.skyscraperSheaf (Mx F y)) f n (n + 1)).hom b' =
        ((ux F y).hom.app (op (nv f (n + 1)))).hom c := by
    intro y
    have h : (cechC Λ ((geomPtAt y).point.skyscraperSheaf (Mx F y)) f).ExactAt (n + 1) :=
      (skyCodeg (geomPtAt y).point (Mx F y) f (fun w => (fiber_map_surjective _ f hcov w).choose)
        fun w => (fiber_map_surjective _ f hcov w).choose_spec).exactAt_succ n
    exact cech_exact_elt _ f n (n + 1) (n + 2) rfl rfl h _ (by rw [cech_d_nat, hc, map_zero])
  choose b' hb' using hex
  let Z : Set Y := (nv f (n + 1)).hom '' supp F c
  have hZ : Z.Finite := (finite_supp F hF c).image _
  have hZc : ∀ y ∈ Z, IsClosed ({y} : Set Y) := by
    rintro _ ⟨t, ht, rfl⟩
    exact isClosed_of_mem_supp F hF c ht
  choose! bs hbs1 hbs2 using fun y (hy : y ∈ Z) => exists_ux_eq F hF hG y (hZc y hy) (b' y)
  refine ⟨∑ y ∈ hZ.toFinset, bs y, eq_of_ux F _ _ fun y => ?_⟩
  rw [← cech_d_nat, map_sum, map_sum]
  by_cases hy : y ∈ Z
  · refine (Finset.sum_eq_single y (fun y' hy' hne => ?_) fun h => absurd (hZ.mem_toFinset.2 hy) h).trans ?_
    · rw [hbs2 y' (hZ.mem_toFinset.1 hy') y hne.symm, map_zero]
    · rw [hbs1 y hy, hb']
  · refine (Finset.sum_eq_zero fun y' hy' => ?_).trans ?_
    · rw [hbs2 y' (hZ.mem_toFinset.1 hy') y (fun h => hy (by rw [h]; exact hZ.mem_toFinset.1 hy')), map_zero]
    · exact ((ux_eq_zero_iff F y c).2 fun a =>
        germ_eq_zero_of_not_mem_supp F c y a fun h => hy ⟨_, h, fib_over y a⟩).symm

end RamanujanPetersson.EtCompact.Cech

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

variable (Λ : Type u) [CommRing Λ]

/-- **Local lifts for `push W.hom`** (`W` separated, quasi-compact, constant degree `n`). -/
theorem exists_push_lift (W : P.Etale) [QuasiCompact W.hom] [IsSeparated W.hom] (n : ℕ)
    (hn : ∀ y : P, Nat.card ((geomPtAt y).point.fiber.obj W) = n)
    {A B : EtSh Λ W.left} (f : A ⟶ B) [Epi f] (x : P) {Z : P.Etale}
    (z : (geomPtAt x).point.fiber.obj Z) (b : B.obj.obj (op ((etPull W.hom).obj Z))) :
    ∃ (M : P.Etale) (d : M ⟶ Z) (m : (geomPtAt x).point.fiber.obj M), (geomPtAt x).point.fiber.map d m = z ∧
      ∃ a : A.obj.obj (op ((etPull W.hom).obj M)),
        (f.hom.app _).hom a = (B.obj.map ((etPull W.hom).map d).op).hom b := by
  classical
  obtain ⟨T, t, τ, -, -, hinj⟩ := exists_split_inj ⊤ W x (by simp)
  have hfin : Finite ((geomPtAt x).point.fiber.obj W) := finite_fiber W x
  obtain ⟨M₀, m₀, d₀, e₀, hd₀, -⟩ := exists_common x z t
  choose V g v hv i hi using fun p => exists_sheet_lift Λ f x m₀ (e₀ ≫ τ p)
    ((B.obj.map (shι (e₀ ≫ τ p) ≫ (etPull W.hom).map d₀).op).hom b)
  obtain ⟨L, c, h, hh⟩ := exists_cone (C := (geomPtAt x).point.fiber.Elements) ⟨M₀, m₀⟩
    (fun p => ⟨(etComp W.hom).obj (V p), v p⟩)
    (fun p => CategoryOfElements.homMk ⟨(etComp W.hom).obj (V p), v p⟩ ⟨M₀, m₀⟩ (upP (g p)) (hv p))
  have hh' : ∀ p, (h p).1 ≫ upP (g p) = c.1 := fun p => congrArg Subtype.val (hh p)
  have hcov := sheet_cover (fun p => c.1 ≫ e₀ ≫ τ p) (bij_of n hn x τ hinj c.1 e₀)
  have hsp : ∀ p, (f.hom.app _).hom ((A.obj.map (dnW (g p) c.1 (h p).1 (hh' p)).op).hom (i p)) =
      (B.obj.map (shι (c.1 ≫ e₀ ≫ τ p)).op).hom
        ((B.obj.map ((etPull W.hom).map (c.1 ≫ d₀)).op).hom b) := fun p => by
    have e : (dnW (g p) c.1 (h p).1 (hh' p) ≫ g p) ≫ shι (e₀ ≫ τ p) ≫ (etPull W.hom).map d₀ =
        shι (c.1 ≫ e₀ ≫ τ p) ≫ (etPull W.hom).map (c.1 ≫ d₀) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (etPull W.hom).map d₀)
        ((Category.assoc _ _ _).trans (dnW_comp (g p) c.1 (h p).1 (hh' p)))).trans
          ((Category.assoc _ _ _).trans
            (congrArg (shι (c.1 ≫ e₀ ≫ τ p) ≫ ·) ((etPull W.hom).map_comp c.1 d₀).symm)))
    rw [NatTrans.naturality_apply (φ := f.hom), hi p, ← mapc, ← mapc, ← mapc]
    exact congrArg (fun k => (B.obj.map k.op).hom b) e
  obtain ⟨a, ha, -⟩ := existsUnique_glue A (fun p => shι (c.1 ≫ e₀ ≫ τ p)) hcov
    (fun p => (A.obj.map (dnW (g p) c.1 (h p).1 (hh' p)).op).hom (i p)) fun p q Z' gi gj hg => by
      refine eq_of_germs A _ _ fun y w => ?_
      obtain rfl := sheet_sep (fun p => c.1 ≫ e₀ ≫ τ p) (sep_of τ hinj c.1 e₀) gi gj hg (fpt y w)
      obtain rfl := shι_cancel _ gi gj hg
      rfl
  have hfa : (f.hom.app _).hom a = (B.obj.map ((etPull W.hom).map (c.1 ≫ d₀)).op).hom b := by
    refine (existsUnique_glue B (fun p => shι (c.1 ≫ e₀ ≫ τ p)) hcov
      (fun p => (B.obj.map (shι (c.1 ≫ e₀ ≫ τ p)).op).hom
        ((B.obj.map ((etPull W.hom).map (c.1 ≫ d₀)).op).hom b)) ?_).unique ?_ ?_
    · exact fun p q Z' gi gj hg => compat_of Λ B (fun p => shι (c.1 ≫ e₀ ≫ τ p))
        ((B.obj.map ((etPull W.hom).map (c.1 ≫ d₀)).op).hom b) p q Z' gi gj hg
    · intro p
      rw [← NatTrans.naturality_apply (φ := f.hom) (shι (c.1 ≫ e₀ ≫ τ p)).op a, ha p, hsp p]
    · intro p
      rfl
  refine ⟨L.1, c.1 ≫ d₀, L.2, ?_, a, hfa⟩
  rw [Functor.map_comp_apply, c.2, hd₀]

/-- **`push W.hom` preserves epimorphisms** for `W` separated, quasi-compact etale of constant degree. -/
theorem push_epi (W : P.Etale) [QuasiCompact W.hom] [IsSeparated W.hom] (n : ℕ)
    (hn : ∀ y : P, Nat.card ((geomPtAt y).point.fiber.obj W) = n)
    {A B : EtSh Λ W.left} (f : A ⟶ B) [Epi f] : Epi ((push W.hom Λ).map f) := by
  refine (epi_iff_stalk Λ _).2 fun x => (ModuleCat.epi_iff_surjective _).2 fun y => ?_
  obtain ⟨Z, z, b, rfl⟩ :=
    (geomPtAt x).point.toPresheafFiber_jointly_surjective (P := ((push W.hom Λ).obj B).obj) y
  obtain ⟨M, d, m, hm, a, ha⟩ := exists_push_lift Λ W n hn f x z b
  refine ⟨germ ((push W.hom Λ).obj A) x m a, (germ_natural ((push W.hom Λ).map f) x m a).trans ?_⟩
  refine (congrArg (germ ((push W.hom Λ).obj B) x m) ha).trans
    ((GenAlg.germ_map ((push W.hom Λ).obj B) x d m b).trans ?_)
  rw [hm]
  rfl

/-- **`push W.hom` is exact** for `W` separated, quasi-compact etale of constant degree. -/
theorem push_preservesFiniteColimits_of_deg (W : P.Etale) [QuasiCompact W.hom] [IsSeparated W.hom] (n : ℕ)
    (hn : ∀ y : P, Nat.card ((geomPtAt y).point.fiber.obj W) = n) :
    PreservesFiniteColimits (push W.hom Λ) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS => by
    have : Epi S.g := hS.epi_g
    have hg := push_epi Λ W n hn S.g
    exact ⟨(RamanujanPetersson.EtCompact.ParSuf.map_shortExact_of_epi (pullAdj W.hom Λ) hS hg).exact, hg⟩

end Lift

end RamanujanPetersson.EtPBC.EtShap

end

end


