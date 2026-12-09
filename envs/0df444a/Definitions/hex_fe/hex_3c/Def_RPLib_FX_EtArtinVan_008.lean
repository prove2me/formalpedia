-- Prove2me | Definitions.hex_fe.hex_3c.Def_RPLib_FX_EtArtinVan_008
-- name    : RPLib_FX_EtArtinVan_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:40:41.890667+00:00
-- url     : https://prove2.me/theorems/fe3c540a-7791-5139-a7fe-8eabc4659c7a
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 008
-- statement:
--   File 008 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
--   * `S4.Def_RP_EtCompact_Supp`: S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)
--   * `S4.Def_RP_EtCompact_KCe`: S4-EtCompact, part 53: the Kummer condition for elements (F7b of plan v5)
--   * `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
--   * `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
--   * `S4.Def_RP_EtPBC_A_O2M2`: S4-EtPBC-A, O2 (MV route), M2: local vanishing of cohomology classes
--   * `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
--   * `S4.Def_RP_EtArtinVan_FreeH`: S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`
--   * `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_ab.hex_95.Def_RPLib_FX_EtArtinVan_005
import Definitions.hex_a7.hex_c8.Def_RPLib_FX_EtArtinVan_006

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 008

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
* `S4.Def_RP_EtCompact_Supp`: S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)
* `S4.Def_RP_EtCompact_KCe`: S4-EtCompact, part 53: the Kummer condition for elements (F7b of plan v5)
* `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
* `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
* `S4.Def_RP_EtPBC_A_O2M2`: S4-EtPBC-A, O2 (MV route), M2: local vanishing of cohomology classes
* `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
* `S4.Def_RP_EtArtinVan_FreeH`: S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`
* `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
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

variable {X : Scheme.{u}} (s : GeomPt X)

variable (Λ : Type u) [CommRing Λ]

theorem stalkAut_comp {τ₁ τ₂ τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (h₁ : τ₁ ≫ s.pt = s.pt) (h₂ : τ₂ ≫ s.pt = s.pt) (hτ : τ ≫ s.pt = s.pt) (e : τ = τ₁ ≫ τ₂) :
    s.stalkAut Λ τ hτ = s.stalkAut Λ τ₂ h₂ ≫ s.stalkAut Λ τ₁ h₁ := by
  subst e
  simp only [stalkAut, autHom_comp s h₁ h₂]
  exact GrothendieckTopology.Point.Hom.sheafFiber_comp _ _

end GeomPt

end RamanujanPetersson.EtSheaves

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

/-- Maps out of the stalk `(Λ_X)_x̄` are determined by their value at `1`. -/
theorem stalk_unitSh_hom_ext (x : X) {N : ModuleCat.{u} Λ} {f g : stalk Λ (unitSh Λ X) x ⟶ N}
    (h : f.hom (oneStalk Λ x) = g.hom (oneStalk Λ x)) : f = g := by
  rw [← cancel_epi (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).inv]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact h

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Spread =====
section

/-!
# S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse

* `constantSheaf_additive'`, `IsLisse.biprod'`: lisse ⊞ lisse is lisse;
* `exists_local_lift`: near every point, `1 ∈ Λ_X` lifts along an epimorphism `g : P ⟶ Λ_X`;
* `exists_section`: such a local lift gives a section `Λ_V → P|_V` of `g|_V`;
* **`isLisse_of_ext`**: in a short exact `0 → G → P → Λ_X → 0` with `G` lisse, `P` is lisse
  (locally `P|_V ≅ G|_V ⊞ Λ_V ≅ (M ⊞ Λ)_V`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- **Local lifts of `1`**: near every point, `1 ∈ Λ_X` lifts along an epimorphism `g : P ⟶ Λ_X`. -/
theorem exists_local_lift {P : EtSh Λ X} (g : P ⟶ unitSh Λ X) [Epi g] (x : X) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ ∃ s : P.obj.obj (op W),
      (g.hom.app (op W)).hom s = (constUnit (ModuleCat.of Λ Λ) W).hom 1 := by
  have hep : Epi (((geomPtAt x).stalkF Λ).map g) := (epi_iff_stalk Λ g).1 inferInstance x
  obtain ⟨p, hp⟩ := (ModuleCat.epi_iff_surjective _).1 hep (oneStalk Λ x)
  obtain ⟨W, b, z, rfl⟩ := (geomPtAt x).point.toPresheafFiber_jointly_surjective (P := P.obj) p
  have h1 : (((geomPtAt x).stalkF Λ).map g).hom (((geomPtAt x).point.toPresheafFiber W b P.obj).hom z) =
      ((geomPtAt x).point.toPresheafFiber W b (unitSh Λ X).obj).hom ((g.hom.app (op W)).hom z) :=
    congrArg (fun φ => φ.hom z) (GrothendieckTopology.Point.toPresheafFiber_naturality
      (Φ := (geomPtAt x).point) g.hom W b)
  have h2 := congrArg (fun φ => φ.hom (1 : Λ)) (constUnit_germ (geomPtAt x) (ModuleCat.of Λ Λ) W b)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  have h3 : (geomPtAt x).point.toPresheafFiber W b (unitSh Λ X).obj ((g.hom.app (op W)).hom z) =
      (geomPtAt x).point.toPresheafFiber W b (unitSh Λ X).obj ((constUnit (ModuleCat.of Λ Λ) W).hom 1) := by
    refine h1.symm.trans (hp.trans ?_)
    exact h2.symm
  obtain ⟨W', f, b', hb', hfz⟩ := ((geomPtAt x).point.toPresheafFiber_eq_iff' W b _ _).1 h3
  obtain ⟨w, hw⟩ := (geomPtAt x).center_mem_range b'
  refine ⟨W', w, hw.trans (center_geomPtAt x), (P.obj.map f.op).hom z, ?_⟩
  have h4 := congrArg (fun φ => φ.hom z) (g.hom.naturality f.op)
  have h5 := (toSheafify X.smallEtaleTopology (constPre (X := X) (ModuleCat.of Λ Λ))).naturality f.op
  change 𝟙 _ ≫ constUnit (ModuleCat.of Λ Λ) W' = constUnit (ModuleCat.of Λ Λ) W ≫ (unitSh Λ X).obj.map f.op at h5
  rw [Category.id_comp] at h5
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h4
  rw [h4, h5]
  exact hfz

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

/-- The stalk value at `1` is the germ of `sc c V`. -/
theorem stalk_sc {F : EtSh Λ X} (c : unitSh Λ X ⟶ F) (y : X) (V : X.Etale)
    (b : (geomPtAt y).point.fiber.obj V) :
    (((geomPtAt y).stalkF Λ).map c).hom (oneStalk Λ y) =
      ((geomPtAt y).point.toPresheafFiber V b F.obj).hom (sc c V) := by
  have h2 := congrArg (fun φ => φ.hom (1 : Λ)) (constUnit_germ (geomPtAt y) (ModuleCat.of Λ Λ) V b)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  have h1 : (((geomPtAt y).stalkF Λ).map c).hom (((geomPtAt y).point.toPresheafFiber V b (unitSh Λ X).obj).hom
      ((constUnit (ModuleCat.of Λ Λ) V).hom 1)) = ((geomPtAt y).point.toPresheafFiber V b F.obj).hom (sc c V) :=
    congrArg (fun φ => φ.hom ((constUnit (ModuleCat.of Λ Λ) V).hom 1))
      (GrothendieckTopology.Point.toPresheafFiber_naturality (Φ := (geomPtAt y).point) c.hom V b)
  rw [← h1, h2]
  rfl

/-- **Vanishing spreads to stalks**: `sc c V = 0` kills the stalk of `c` at every point of the image of `V`. -/
theorem stalk_eq_zero_of {F : EtSh Λ X} (c : unitSh Λ X ⟶ F) {V : X.Etale} {w : V.left} {y : X}
    (hw : V.hom w = y) (h0 : sc c V = 0) : (((geomPtAt y).stalkF Λ).map c).hom (oneStalk Λ y) = 0 := by
  obtain ⟨b⟩ := GeomPt.exists_fiber (geomPtAt y) V w (hw.trans (center_geomPtAt y).symm)
  rw [stalk_sc c y V b, h0, map_zero]
  rfl

/-- `c = 0` as soon as every point has an étale neighbourhood on which `c(1)` vanishes. -/
theorem eq_zero_of {F : EtSh Λ X} (c : unitSh Λ X ⟶ F)
    (h : ∀ y : X, ∃ (V : X.Etale) (w : V.left), V.hom w = y ∧ sc c V = 0) : c = 0 := by
  refine hom_ext_stalk Λ fun y => ?_
  obtain ⟨V, w, hw, h0⟩ := h y
  refine stalk_unitSh_hom_ext Λ y ?_
  rw [stalk_eq_zero_of c hw h0, Functor.map_zero]
  rfl

/-- **Local lifts**: along an epimorphism `φ : F ⟶ G`, `sc c` lifts on an étale neighbourhood of every point. -/
theorem exists_local_sc {F G : EtSh Λ X} (φ : F ⟶ G) [Epi φ] (c : unitSh Λ X ⟶ G) (y : X) :
    ∃ (V : X.Etale) (w : V.left), V.hom w = y ∧ ∃ s : F.obj.obj (op V), (φ.hom.app (op V)).hom s = sc c V := by
  have hep : Epi (((geomPtAt y).stalkF Λ).map φ) := (epi_iff_stalk Λ φ).1 inferInstance y
  obtain ⟨p, hp⟩ := (ModuleCat.epi_iff_surjective _).1 hep ((((geomPtAt y).stalkF Λ).map c).hom (oneStalk Λ y))
  obtain ⟨W, b, z, rfl⟩ := (geomPtAt y).point.toPresheafFiber_jointly_surjective (P := F.obj) p
  have h1 : (((geomPtAt y).stalkF Λ).map φ).hom (((geomPtAt y).point.toPresheafFiber W b F.obj).hom z) =
      ((geomPtAt y).point.toPresheafFiber W b G.obj).hom ((φ.hom.app (op W)).hom z) :=
    congrArg (fun ψ => ψ.hom z) (GrothendieckTopology.Point.toPresheafFiber_naturality
      (Φ := (geomPtAt y).point) φ.hom W b)
  have h3 : (geomPtAt y).point.toPresheafFiber W b G.obj ((φ.hom.app (op W)).hom z) =
      (geomPtAt y).point.toPresheafFiber W b G.obj (sc c W) :=
    h1.symm.trans (hp.trans (stalk_sc c y W b))
  obtain ⟨W', f, b', hb', hfz⟩ := ((geomPtAt y).point.toPresheafFiber_eq_iff' W b _ _).1 h3
  obtain ⟨w, hw⟩ := (geomPtAt y).center_mem_range b'
  refine ⟨W', w, hw.trans (center_geomPtAt y), (F.obj.map f.op).hom z, ?_⟩
  have h4 := congrArg (fun ψ => ψ.hom z) (φ.hom.naturality f.op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h4
  rw [h4]
  exact hfz.trans (sc_map c f)

end General

section Spec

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

end ObsSub

variable (A : Type) [CommRing A] [IsDomain A]

section Sheaves

end Sheaves

section Good

variable {A} {Λ : Type} [CommRing Λ] {F : EtSh Λ (Spec (CommRingCat.of A))}

/-- `y ∈ Good c` iff the stalk of `c` at `y` kills `1`. -/
theorem good_iff (c : unitSh Λ (Spec (CommRingCat.of A)) ⟶ F) (y : Spec (CommRingCat.of A)) :
    y ∈ Supp.Good A c ↔ (((geomPtAt y).stalkF Λ).map c).hom (oneStalk Λ y) = 0 := by
  constructor
  · rintro ⟨V, w, hw, h0⟩
    exact Supp.stalk_eq_zero_of c hw h0
  · intro h
    have h3 : ((geomPtAt y).point.toPresheafFiber _ (geomPtAt y).top F.obj).hom (Supp.sc c (etId _)) =
        ((geomPtAt y).point.toPresheafFiber _ (geomPtAt y).top F.obj).hom 0 :=
      (Supp.stalk_sc c y (etId _) (geomPtAt y).top).symm.trans (h.trans (LinearMap.map_zero _).symm)
    obtain ⟨W', f, b', -, hfz⟩ := ((geomPtAt y).point.toPresheafFiber_eq_iff' _ (geomPtAt y).top _ _).1 h3
    obtain ⟨w, hw⟩ := (geomPtAt y).center_mem_range b'
    exact ⟨W', w, hw.trans (center_geomPtAt y), (Supp.sc_map c f).symm.trans (hfz.trans (LinearMap.map_zero _))⟩

theorem good_sub (c c' : unitSh Λ (Spec (CommRingCat.of A)) ⟶ F) {y : Spec (CommRingCat.of A)}
    (h : y ∈ Supp.Good A c) (h' : y ∈ Supp.Good A c') : y ∈ Supp.Good A (c - c') := by
  rw [good_iff] at h h' ⊢
  rw [Functor.map_sub, ModuleCat.hom_sub, LinearMap.sub_apply, h, h', sub_self]

end Good

end RamanujanPetersson.EtCompact.KCe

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

theorem unitCoord_oneStalk : unitCoord Λ x (oneStalk Λ x) = 1 := by
  show ((constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).inv ≫
    (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).hom).hom (1 : Λ) = 1
  rw [Iso.inv_hom_id]
  rfl

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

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

theorem s1_shortExact : (s1 φ).ShortExact where
  exact := by
    let ψ : s1 φ ⟶ ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ) :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := Abelian.image.ι φ
        comm₁₂ := by simp
        comm₂₃ := by
          show 𝟙 _ ≫ φ = Abelian.factorThruImage φ ≫ Abelian.image.ι φ
          rw [Abelian.image.fac, Category.id_comp] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel φ))

/-- `0 → im φ → G → coker φ → 0`. -/
abbrev s2 : ShortComplex C :=
  ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ) (by
    rw [← cancel_epi (Abelian.factorThruImage φ), ← Category.assoc, Abelian.image.fac, cokernel.condition,
      Limits.comp_zero])

theorem s2_shortExact : (s2 φ).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)

end Devissage

section Curves

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtArtinVan_KumLoc =====
section

/-!
# S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)

* `LocGen x π`: `π ∈ x` generates `x` near `x` (`s * x ⊆ (π)` for some `s ∉ x`);
* `LocPow d y π`: near `y`, `π` is a unit times a `d`-th power (`π * s ^ n = w * t ^ d`, `s, w ∉ y`);
* `KumUnif A d`: every nonzero prime `x` has a `π` with `LocGen x π` and `LocPow d y π` at every other `y`
  (the class group of a Dedekind `A` is `d`-divisible: `div π = x + d D`);
* **`exists_mul_eq_unit_mul_pow'`**, **`exists_lf'`**: `KumEt.exists_mul_eq_unit_mul_pow` and `LFq.exists_lf` for a
  prime `x` with `LocGen x π` in place of `x = (π)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

section LF

end LF

section LFq

variable {A B Ω : Type} [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
  [Field Ω] [Algebra A Ω]

/-- **Local factorisation after `φ`** at a prime over `x` with `LocGen x π`. -/
theorem exists_lf' (φ : B →ₐ[A] Ω) (P₀ : Ideal B) [P₀.IsPrime] (hker : RingHom.ker φ ≤ P₀) (x : Ideal A) (π : A)
    (hP₀ : P₀.comap (algebraMap A B) = x) (hπx : LocGen x π) (hπ : algebraMap A Ω π ≠ 0) {c : B}
    (hc : φ c ≠ 0) :
    ∃ (n : ℕ) (v s : B), v ∉ P₀ ∧ s ∉ P₀ ∧ φ s * φ c = φ v * algebraMap A Ω π ^ n := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : x.IsPrime := hP₀ ▸ Ideal.comap_isPrime (algebraMap A B) P₀
  have hJ : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hmk : RingHom.ker (Ideal.Quotient.mk (RingHom.ker φ)) ≤ P₀ := by rw [Ideal.mk_ker]; exact hker
  have hw : (P₀.map (Ideal.Quotient.mk (RingHom.ker φ))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hmk
  have hcm : (P₀.map (Ideal.Quotient.mk (RingHom.ker φ))).comap (Ideal.Quotient.mk (RingHom.ker φ)) = P₀ := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hmk
  have hwA : (P₀.map (Ideal.Quotient.mk (RingHom.ker φ))).comap (algebraMap A (B ⧸ RingHom.ker φ)) = x := by
    rw [IsScalarTower.algebraMap_eq A B (B ⧸ RingHom.ker φ), ← Ideal.comap_comap, Ideal.Quotient.algebraMap_eq,
      hcm, hP₀]
  have hmem : ∀ z : B, Ideal.Quotient.mk (RingHom.ker φ) z = 0 ↔ φ z = 0 := fun z => by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact RingHom.mem_ker
  have hπ' : algebraMap A (B ⧸ RingHom.ker φ) π ≠ 0 := by
    rw [← Ideal.Quotient.mk_algebraMap]
    intro h
    rw [hmem, AlgHom.commutes] at h
    exact hπ h
  have hc' : Ideal.Quotient.mk (RingHom.ker φ) c ≠ 0 := fun h => hc ((hmem c).1 h)
  obtain ⟨n, v', s', hv, hs, heq⟩ := exists_mul_eq_unit_mul_pow' x π hπx _ hwA hπ' hc'
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
  refine ⟨n, v, s, fun h => hv (Ideal.mem_map_of_mem _ h), fun h => hs (Ideal.mem_map_of_mem _ h), ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, ← map_pow, ← map_mul, Ideal.Quotient.eq, RingHom.mem_ker,
    map_sub, sub_eq_zero, map_mul, map_mul, map_pow, AlgHom.commutes] at heq
  exact heq

end LFq

end RamanujanPetersson.EtArtinVan.Ded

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
  RamanujanPetersson.EtPBC.GenAlg

universe u

variable {Λ : Type u} [CommRing Λ] {P : Scheme.{u}}

/-- **Local lifts along an epimorphism.** -/
theorem exists_local_lift {A B : EtSh Λ P} (π : A ⟶ B) [Epi π] (x : P) {Z : P.Etale}
    (z : (geomPtAt x).point.fiber.obj Z) (b : B.obj.obj (op Z)) :
    ∃ (N : P.Etale) (a : N ⟶ Z) (n : (geomPtAt x).point.fiber.obj N), (geomPtAt x).point.fiber.map a n = z ∧
      ∃ i : A.obj.obj (op N), (π.hom.app (op N)).hom i = (B.obj.map a.op).hom b := by
  have hep : Epi (((geomPtAt x).stalkF Λ).map π) := (epi_iff_stalk Λ π).1 inferInstance x
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 hep (germ B x z b)
  obtain ⟨V, c, p, rfl⟩ := (geomPtAt x).point.toPresheafFiber_jointly_surjective (P := A.obj) y
  have h2 : ((geomPtAt x).point.toPresheafFiber V c B.obj).hom ((π.hom.app (op V)).hom p) =
      ((geomPtAt x).point.toPresheafFiber Z z B.obj).hom b :=
    (germ_natural π x c p).symm.trans hy
  obtain ⟨U, f₁, f₀, u, hu, hf⟩ :=
    exists_common_rep' (geomPtAt x).point B.obj (j₁ := ⟨V, c⟩) (j₀ := ⟨Z, z⟩) _ _ h2
  refine ⟨U, f₀, u, hu, (A.obj.map f₁.op).hom p, ?_⟩
  exact (NatTrans.naturality_apply (φ := π.hom) f₁.op p).trans hf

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

variable (Λ : Type u) [CommRing Λ]

/-- A local lift on one sheet, with a fibre point over `x̄` upstairs. -/
theorem exists_sheet_lift {A B : EtSh Λ W.left} (f : A ⟶ B) [Epi f] (x : P) {M₀ : P.Etale}
    (m₀ : (geomPtAt x).point.fiber.obj M₀) (s : M₀ ⟶ W) (b' : B.obj.obj (op (shObj s))) :
    ∃ (V : W.left.Etale) (g : V ⟶ shObj s) (v : (geomPtAt x).point.fiber.obj ((etComp W.hom).obj V)),
      (geomPtAt x).point.fiber.map (upP g) v = m₀ ∧
        ∃ i : A.obj.obj (op V), (f.hom.app _).hom i = (B.obj.map g.op).hom b' := by
  obtain ⟨a, ha⟩ := exists_fib_over (shObj s) (fpt x m₀)
  obtain ⟨V, g, w, hw, i, hi⟩ :=
    RamanujanPetersson.EtPBC.EtMV.exists_local_lift f ((shObj s).hom (fpt x m₀)) a b'
  have hpt : (upP g).left (fpt ((shObj s).hom (fpt x m₀)) w : V.left) = fpt x m₀ :=
    (fib_left_map g ((shObj s).hom (fpt x m₀)) w).symm.trans
      ((congrArg (fpt ((shObj s).hom (fpt x m₀))) hw).trans ha)
  obtain ⟨v, hv, -⟩ := exists_lift_fib (upP g) x m₀ (fpt ((shObj s).hom (fpt x m₀)) w : V.left) hpt
  exact ⟨V, g, v, hv, i, hi⟩

end Lift

end RamanujanPetersson.EtPBC.EtShap

end

end

-- ===== S4.Def_RP_EtArtinVan_FreeH =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`

* **`H_pi_eq_zero`**: on any scheme `Y`, `H^n(Y, Λ) = 0` gives `H^n(Y, (ι → Λ)_Y) = 0` for finite `ι`
  (`𝟙 = ∑ᵢ pᵢ ≫ jᵢ` on the constant sheaf and `Ext` is additive).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable {Y : Scheme.{0}} {Λ : Type} [CommRing Λ]

/-- **`H^n(Y, Λ^ι) = 0` from `H^n(Y, Λ) = 0`** (finite `ι`). -/
theorem H_pi_eq_zero (ι : Type) [Finite ι] (n : ℕ) (h0 : ∀ e : H Λ (unitSh Λ Y) n, e = 0)
    (e : H Λ (constSh Λ Y (ModuleCat.of Λ (ι → Λ))) n) : e = 0 := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let p : ι → (constSh Λ Y (ModuleCat.of Λ (ι → Λ)) ⟶ unitSh Λ Y) := fun i =>
    (constantSheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)).map
      (ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => Λ) i))
  let j : ι → (unitSh Λ Y ⟶ constSh Λ Y (ModuleCat.of Λ (ι → Λ))) := fun i =>
    (constantSheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)).map
      (ModuleCat.ofHom (LinearMap.single Λ (fun _ : ι => Λ) i))
  have htot : ∑ i, p i ≫ j i = 𝟙 (constSh Λ Y (ModuleCat.of Λ (ι → Λ))) := by
    simp only [p, j, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_sum,
      sum_proj_single, CategoryTheory.Functor.map_id]
  let φ : (constSh Λ Y (ModuleCat.of Λ (ι → Λ)) ⟶ constSh Λ Y (ModuleCat.of Λ (ι → Λ))) →+
      H Λ (constSh Λ Y (ModuleCat.of Λ (ι → Λ))) n :=
    { toFun := fun g => e.comp (Ext.mk₀ g) (add_zero n)
      map_zero' := by simp only [Ext.mk₀_zero, Ext.comp_zero]
      map_add' := fun g g' => by simp only [Ext.mk₀_add, Ext.comp_add] }
  have hφ : ∀ i, φ (p i ≫ j i) = 0 := by
    intro i
    show e.comp (Ext.mk₀ (p i ≫ j i)) (add_zero n) = 0
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, h0 (e.comp (Ext.mk₀ (p i)) (add_zero n)),
      Ext.zero_comp]
  calc e = φ (𝟙 _) := (Ext.comp_mk₀_id e).symm
    _ = φ (∑ i, p i ≫ j i) := by rw [htot]
    _ = ∑ i, φ (p i ≫ j i) := map_sum φ _ _
    _ = 0 := Finset.sum_eq_zero fun i _ => hφ i

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_A1Ex =====
section

/-!
# S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`

* `H_eq_zero_of_epi`: `H^n(X, G) = 0` for an epi `P ⟶ G` with `H^n(X, P) = 0` and `H^(n+1)(X, ker) = 0`;
* **`A1.H_add_three_eq_zero_all`**: `H^(n+3)(A¹_k, F) = 0` for every sheaf `F` (`k = k̄`, `ℓ ≠ char k`, `ℓ^m Λ = 0`);
* **`A1.H_two_eq_zero_of_epi`**: an epi `P ⟶ G` on `A¹_k` with `H²(A¹_k, P) = 0` gives `H²(A¹_k, G) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

/-- `H^n(X, G) = 0` for an epi `P ⟶ G` with `H^n(X, P) = 0` and `H^(n+1)(X, ker) = 0`. -/
theorem H_eq_zero_of_epi {X : Scheme.{u}} {Λ : Type u} [CommRing Λ] {P G : EtSh Λ X} (f : P ⟶ G) [Epi f]
    (n : ℕ) (hP : ∀ e : H Λ P n, e = 0) (hK : ∀ e : H Λ (kernel f) (n + 1), e = 0) (e : H Λ G n) : e = 0 := by
  have hS : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS e rfl (hK _)
  rw [← hx₂, hP x₂, Abelian.Ext.zero_comp]

end RamanujanPetersson.EtArtinVan.Lisse

end

end


