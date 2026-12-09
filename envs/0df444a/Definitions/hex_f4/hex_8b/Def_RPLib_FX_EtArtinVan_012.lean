-- Prove2me | Definitions.hex_f4.hex_8b.Def_RPLib_FX_EtArtinVan_012
-- name    : RPLib_FX_EtArtinVan_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:02:28.289391+00:00
-- url     : https://prove2.me/theorems/f48b098f-d1f3-51ed-9458-d24b16caeaa8
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 012
-- statement:
--   File 012 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
--   * `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
--   * `S4.Def_RP_EtSheaves_FVRes`: S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse
--   * `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
--   * `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
--   * `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
--   * `S4.Def_RP_EtCompact_GalLift`: S4-EtCompact, part 44: lifting sections over a field point through Galois-fixed stalk elements (GM1)
--   * `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
--   * `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
--   * `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
--   * `S4.Def_RP_EtSheaves_ChartAlg`: S4-EtSheaves, O10f part e1: etale charts with one generic point (algebra)
--   * `S4.Def_RP_EtSheaves_SpecEs`: S4-EtSheaves, part 32: every discrete Galois module is the stalk of a sheaf over a field
--   * `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
--   * `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--   * `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
--   * `S4.Def_RP_EtCompact_R2Gen`: S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)
--   * `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
--   * `S4.Def_RP_EtCompact_KDecAt`: S4-EtCompact, part 58: Kummer decomposition of the obstruction at a fibre point (F7e3 of plan v5)
--   * `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
--   * `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--   * `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_fe.hex_3c.Def_RPLib_FX_EtArtinVan_008
import Definitions.hex_18.hex_d0.Def_RPLib_FX_EtArtinVan_011

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 012

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_TorSec`: S4-EtSheaves, part O10d-2(i): sections over `T ×_X Y` for a Galois cover
* `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
* `S4.Def_RP_EtSheaves_FVRes`: S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse
* `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
* `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtSheaves_SpecPt`: S4-EtSheaves, part 29: geometric points of the spectrum of a field
* `S4.Def_RP_EtCompact_FibPt`: S4-EtCompact, part 48: fibre points of the generic geometric point (F4b of plan v5)
* `S4.Def_RP_EtCompact_GalLift`: S4-EtCompact, part 44: lifting sections over a field point through Galois-fixed stalk elements (GM1)
* `S4.Def_RP_EtCompact_LT`: S4-EtCompact, part 51: local triviality of Kummer-unit obstructions (F6 of plan v5)
* `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
* `S4.Def_RP_EtSheaves_GenChart`: S4-EtSheaves, O10f part d: standard etale charts with one generic point
* `S4.Def_RP_EtSheaves_ChartAlg`: S4-EtSheaves, O10f part e1: etale charts with one generic point (algebra)
* `S4.Def_RP_EtSheaves_SpecEs`: S4-EtSheaves, part 32: every discrete Galois module is the stalk of a sheaf over a field
* `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
* `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
* `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
* `S4.Def_RP_EtCompact_R2Gen`: S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)
* `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
* `S4.Def_RP_EtCompact_KDecAt`: S4-EtCompact, part 58: Kummer decomposition of the obstruction at a fibre point (F7e3 of plan v5)
* `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
* `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
* `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
-/

set_option autoImplicit false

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

end Glue

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

variable {C}

/-- Every point of `T ×_X Y` lies on some section `ι σ`. -/
theorem exists_secL_apply (T : (SY C).Etale) (p : tpL T) :
    ∃ (σ : C.G) (q : T.left), secL T σ q = p := by
  let P := tpL T
  let fp := P.fromSpecResidueField p
  let a : Spec (P.residueField p) ⟶ T.left := fp ≫ pullback.fst (T.hom ≫ pr C) (pr C)
  let b : Spec (P.residueField p) ⟶ SY C := fp ≫ pullback.snd (T.hom ≫ pr C) (pr C)
  have hab : (a ≫ T.hom) ≫ pr C = b ≫ pr C := by
    simp only [a, b, Category.assoc]
    rw [pullback.condition]
  obtain ⟨σ, hσ⟩ := exists_eq_comp C (Spec.preimage (a ≫ T.hom)).hom (Spec.preimage b).hom (by
    rw [← Spec.map_preimage (a ≫ T.hom), ← Spec.map_preimage b] at hab
    dsimp only [pr] at hab
    rw [← Spec.map_comp, ← Spec.map_comp] at hab
    simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective hab))
  have hb : b = (a ≫ T.hom) ≫ act C σ := by
    rw [← Spec.map_preimage b, ← Spec.map_preimage (a ≫ T.hom), act, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (by rw [hσ]; rfl)
  have hfp : fp = a ≫ secL T σ := by
    refine pullback.hom_ext (f := T.hom ≫ pr C) (g := pr C) ?_ ?_
    · rw [Category.assoc, secL_fst, Category.comp_id]
    · rw [Category.assoc, secL_snd, ← Category.assoc, ← hb]
  refine ⟨σ, a (IsLocalRing.closedPoint (P.residueField p)), ?_⟩
  have := P.fromSpecResidueField_apply p (IsLocalRing.closedPoint (P.residueField p))
  rw [show P.fromSpecResidueField p = fp from rfl, hfp] at this
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans this

/-- The sections `ι σ` cover `T ×_X Y`. -/
theorem sec_cover (T : (SY C).Etale) :
    Sieve.ofArrows (fun _ : C.G => tx T) (sec T) ∈ (SX A).smallEtaleTopology (tp T) := by
  rw [mem_smallEtale_iff]
  intro p
  obtain ⟨σ, q, hq⟩ := exists_secL_apply T p
  exact ⟨tx T, sec T σ, q, Sieve.ofArrows_mk _ _ σ, hq⟩

variable (Λ : Type) [CommRing Λ]

/-- **Sections over `T ×_X Y`**: every family over the sections `ι σ` glues uniquely. -/
theorem existsUnique_sec (F : EtSh Λ (SX A)) (T : (SY C).Etale) (x : C.G → F.obj.obj (op (tx T))) :
    ∃! s, ∀ σ, (F.obj.map (sec T σ).op).hom s = x σ := by
  classical
  refine existsUnique_glue F (sec T) (sec_cover T) x fun i j W gi gj e => ?_
  have hg := sec_left_eq gi gj e
  subst hg
  by_cases hij : i = j
  · subst hij
    rfl
  · have hz := isZero_obj_of_isEmpty Λ F W (isEmpty_of_sec hij gi e)
    exact (ModuleCat.subsingleton_of_isZero hz).elim _ _

theorem secMap_bijective (F : EtSh Λ (SX A)) (T : (SY C).Etale) : Function.Bijective (secMap Λ F T) := by
  refine ⟨fun s t hst => ?_, fun x => ?_⟩
  · obtain ⟨u, -, hu⟩ := existsUnique_sec Λ F T (secMap Λ F T s)
    exact (hu s fun σ => rfl).trans (hu t fun σ => (congrFun hst σ).symm).symm
  · obtain ⟨s, hs, -⟩ := existsUnique_sec Λ F T x
    exact ⟨s, funext hs⟩

/-- **`F(T ×_X Y) ≅ Π_G F(T)`** for every etale sheaf `F` on `X`. -/
def secEquiv (F : EtSh Λ (SX A)) (T : (SY C).Etale) :
    F.obj.obj (op (tp T)) ≃ₗ[Λ] (C.G → F.obj.obj (op (tx T))) :=
  LinearEquiv.ofBijective (secMap Λ F T) (secMap_bijective Λ F T)

@[simp] theorem secEquiv_apply (F : EtSh Λ (SX A)) (T : (SY C).Etale) (s : F.obj.obj (op (tp T))) (σ : C.G) :
    secEquiv Λ F T s σ = (F.obj.map (sec T σ).op).hom s := rfl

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

end EqSh

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

variable (Λ : Type) [CommRing Λ] (V : Type) [AddCommGroup V] [Module Λ V]

variable {V} (ρ : Representation Λ C.G V)

variable {C}

/-- **Sections of `F_V` over `T` etale over `Y`**: `s(τσ) = ρ(σ⁻¹) s(τ)`. -/
theorem mem_FV_iff (T : (SY C).Etale) (s : (VX A Λ V).obj.obj (op (tp T))) :
    s ∈ eqSecSub (SV C Λ V) (aS C Λ V) (bS C Λ ρ) (tx T) ↔
      ∀ σ τ : C.G, ((VX A Λ V).obj.map (sec T (τ * σ)).op).hom s =
        ((th C Λ ρ σ).hom.app (op (tx T))).hom (((VX A Λ V).obj.map (sec T τ).op).hom s) := by
  constructor
  · intro hs σ τ
    have h := congrArg ((VX A Λ V).obj.map (sec T τ).op).hom
      ((mem_eqSecSub (U := tx T) (SV C Λ V) (aS C Λ V) (bS C Λ ρ) s).1 hs σ)
    calc ((VX A Λ V).obj.map (sec T (τ * σ)).op).hom s
        = ((VX A Λ V).obj.map (sec T τ).op).hom (((VX A Λ V).obj.map (tE C σ (tx T)).op).hom s) := by
          rw [map_map_apply (VX A Λ V) (tE C σ (tx T)) (sec T τ) s, sec_tE]
      _ = ((VX A Λ V).obj.map (sec T τ).op).hom (((th C Λ ρ σ).hom.app (op (tp T))).hom s) := h
      _ = _ := (app_map (th C Λ ρ σ) (sec T τ) s).symm
  · intro h
    refine (mem_eqSecSub (U := tx T) (SV C Λ V) (aS C Λ V) (bS C Λ ρ) s).2 fun σ => ?_
    change ((VX A Λ V).obj.map (tE C σ (tx T)).op).hom s = ((th C Λ ρ σ).hom.app (op (tp T))).hom s
    refine (secMap_bijective Λ (VX A Λ V) T).1 (funext fun τ => ?_)
    change ((VX A Λ V).obj.map (sec T τ).op).hom (((VX A Λ V).obj.map (tE C σ (tx T)).op).hom s) =
      ((VX A Λ V).obj.map (sec T τ).op).hom (((th C Λ ρ σ).hom.app (op (tp T))).hom s)
    rw [map_map_apply (VX A Λ V) (tE C σ (tx T)) (sec T τ) s, sec_tE, ← app_map (th C Λ ρ σ) (sec T τ) s]
    exact h σ τ

end TorSec

end RamanujanPetersson.EtSheaves

end

end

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

/-- The family `τ ↦ ρ(τ⁻¹) v` glued over `T ×_X Y`. -/
def glueV (T : (SY C).Etale) (v : (VX A Λ V).obj.obj (op (tx T))) : (VX A Λ V).obj.obj (op (tp T)) :=
  (secEquiv Λ (VX A Λ V) T).symm (fun τ => ((th C Λ ρ τ).hom.app (op (tx T))).hom v)

theorem sec_glueV (T : (SY C).Etale) (v : (VX A Λ V).obj.obj (op (tx T))) (τ : C.G) :
    ((VX A Λ V).obj.map (sec T τ).op).hom (glueV Λ ρ T v) = ((th C Λ ρ τ).hom.app (op (tx T))).hom v :=
  congrFun ((secEquiv Λ (VX A Λ V) T).apply_symm_apply
    (fun τ => ((th C Λ ρ τ).hom.app (op (tx T))).hom v)) τ

theorem glueV_mem (T : (SY C).Etale) (v : (VX A Λ V).obj.obj (op (tx T))) :
    glueV Λ ρ T v ∈ eqSecSub (SV C Λ V) (aS C Λ V) (bS C Λ ρ) (tx T) :=
  (mem_FV_iff Λ ρ T _).2 fun σ τ => by
    rw [sec_glueV, sec_glueV, th_app_comp]

end RamanujanPetersson.EtSheaves.TorSec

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

variable (Λ : Type u) [CommRing Λ]

/-- **The Galois representation on a stalk**: `Gal(Ω/κ(x))` acts on `F_x̄`. -/
def galRep (F : EtSh Λ X) (x : X) : Representation Λ (Gal x) (stalk Λ F x) where
  toFun σ := (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F).hom
  map_one' := congrArg (fun t => (t.app F).hom)
    (GeomPt.stalkAut_id (geomPtAt x) Λ (galSpec_comp x 1) (galSpec_one x))
  map_mul' σ ρ := congrArg (fun t => (t.app F).hom)
    (GeomPt.stalkAut_comp (geomPtAt x) Λ (galSpec_comp x σ) (galSpec_comp x ρ) (galSpec_comp x (σ * ρ))
      (galSpec_mul x σ ρ))

end RamanujanPetersson.EtSheaves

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

/-- **An automorphism of `Spec Ω` over `X` moves a lift to `Y` by a unique `g ∈ G`.** -/
theorem existsUnique_act {Ω : Type} [Field Ω] (l : Spec (CommRingCat.of Ω) ⟶ SY C)
    (τ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω)) (hτ : τ ≫ l ≫ pr C = l ≫ pr C) :
    ∃! g : C.G, τ ≫ l = l ≫ act C g := by
  obtain ⟨γ, rfl⟩ : ∃ γ, Spec.map γ = l := ⟨_, Spec.map_preimage l⟩
  obtain ⟨β, rfl⟩ : ∃ β, Spec.map β = τ := ⟨_, Spec.map_preimage τ⟩
  have key : ∀ g : C.G, Spec.map β ≫ Spec.map γ = Spec.map γ ≫ act C g ↔
      γ ≫ β = CommRingCat.ofHom (rh C g) ≫ γ := by
    intro g
    rw [act, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  have hA : γ.hom.comp (algebraMap A C.B) = (γ ≫ β).hom.comp (algebraMap A C.B) := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap A C.B) ≫ γ ≫ β) =
        Spec.map (CommRingCat.ofHom (algebraMap A C.B) ≫ γ) := by
      simpa only [Spec.map_comp, Category.assoc] using hτ
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective h1)).symm
  obtain ⟨σ, hσ⟩ := exists_eq_comp C γ.hom (γ ≫ β).hom hA
  have hσ' : γ ≫ β = CommRingCat.ofHom (rh C σ) ≫ γ := CommRingCat.hom_ext hσ
  refine ⟨σ, (key σ).2 hσ', fun g hg => ?_⟩
  exact eq_of_comp_eq C γ.hom (congrArg CommRingCat.Hom.hom (((key g).1 hg).symm.trans hσ'))

/-- The element of `G` by which `τ` (over `X`) moves the lift `t`. -/
def actOf (t : GeomPt (SY C)) (τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω))
    (hτ : τ ≫ (t.map (pr C)).pt = (t.map (pr C)).pt) : C.G :=
  (existsUnique_act t.pt τ hτ).exists.choose

theorem actOf_spec (t : GeomPt (SY C)) (τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω))
    (hτ : τ ≫ (t.map (pr C)).pt = (t.map (pr C)).pt) : τ ≫ t.pt = t.pt ≫ act C (actOf t τ hτ) :=
  (existsUnique_act t.pt τ hτ).exists.choose_spec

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

variable (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C)

/-- The element of `G` by which `τ` (over `X`) moves the lift `l`. -/
def actOfL (hl : l ≫ pr C = s.pt) (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt) : C.G :=
  actOf (liftPt s l) τ (liftPt_comp s l hl τ hτ)

end Act

end RamanujanPetersson.EtSheaves.TorSec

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

/-- The Galois action on the fibre functor of `geomPtAt x`: `σ` sends a lift `a` to `Spec σ ≫ a`. -/
def galAct {X : Scheme.{u}} (x : X) (σ : Gal x) : (geomPtAt x).point.fiber ⟶ (geomPtAt x).point.fiber :=
  ((geomPtAt x).autHom (galSpec x σ) (galSpec_comp x σ)).hom

theorem galAct_left {X : Scheme.{u}} (x : X) (σ : Gal x) (U : X.Etale) (a : (geomPtAt x).point.fiber.obj U) :
    ((geomPtAt x).liftOf ((galAct x σ).app U a)).left = galSpec x σ ≫ ((geomPtAt x).liftOf a).left := rfl

theorem galAct_mul {X : Scheme.{u}} (x : X) (σ τ : Gal x) (U : X.Etale) (a : (geomPtAt x).point.fiber.obj U) :
    (galAct x (σ * τ)).app U a = (galAct x σ).app U ((galAct x τ).app U a) := by
  refine fiber_ext _ ?_
  rw [galAct_left, galAct_left, galAct_left, galSpec_mul]
  exact Category.assoc _ _ _

theorem galAct_one {X : Scheme.{u}} (x : X) (U : X.Etale) (a : (geomPtAt x).point.fiber.obj U) :
    (galAct x 1).app U a = a := by
  refine fiber_ext _ ?_
  rw [galAct_left, galSpec_one]
  exact Category.id_comp _

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)]

/-- **Transitivity**: `Gal(Ω/κ(x0))` acts transitively on the fibre of an etale `Spec R → X`, `R` a field. -/
theorem fiber_transitive {L : Type u} [Field L] (h : Spec (CommRingCat.of L) ⟶ X) (hh : Etale h)
    (b₁ b₂ : (geomPtAt x0).point.fiber.obj (MorphismProperty.Over.mk ⊤ h hh)) :
    ∃ σ : Gal x0, (galAct x0 σ).app _ b₁ = b₂ := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (h ≫ inv (X.fromSpecResidueField x0))
  have hφ' : Spec.map φ ≫ X.fromSpecResidueField x0 = h := by
    rw [hφ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨ψ₁, hψ₁⟩ : ∃ ψ : CommRingCat.of L ⟶ CommRingCat.of (SeparableClosure (X.residueField x0)),
      Spec.map ψ = ((geomPtAt x0).liftOf b₁).left := Spec.map_surjective _
  obtain ⟨ψ₂, hψ₂⟩ : ∃ ψ : CommRingCat.of L ⟶ CommRingCat.of (SeparableClosure (X.residueField x0)),
      Spec.map ψ = ((geomPtAt x0).liftOf b₂).left := Spec.map_surjective _
  have e₁ := lift_eq x0 φ ψ₁ (by
    rw [hφ']; exact (congrArg (· ≫ h) hψ₁).trans (Over.w ((geomPtAt x0).liftOf b₁)))
  have e₂ := lift_eq x0 φ ψ₂ (by
    rw [hφ']; exact (congrArg (· ≫ h) hψ₂).trans (Over.w ((geomPtAt x0).liftOf b₂)))
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comp (K := X.residueField x0) (L := L)
    (Ω := SeparableClosure (X.residueField x0)) φ.hom ψ₁.hom ψ₂.hom
    (congrArg CommRingCat.Hom.hom e₁) (congrArg CommRingCat.Hom.hom e₂)
  have key : galSpec x0 σ ≫ Spec.map ψ₁ = Spec.map ψ₂ := by
    rw [galSpec, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun t => hσ t))
  exact ⟨σ, fiber_ext _ ((congrArg (galSpec x0 σ ≫ ·) hψ₁).symm.trans (key.trans hψ₂))⟩

/-- **Residue-field neighbourhoods**: every fibre element `a` over `U` is the image of a fibre element `b` of an etale
`V ⟶ U` (namely `Spec κ(u) → U`) on whose fibre the Galois group acts transitively. -/
theorem exists_nbhd (U : X.Etale) (a : (geomPtAt x0).point.fiber.obj U) :
    ∃ (V : X.Etale) (g : V ⟶ U) (b : (geomPtAt x0).point.fiber.obj V),
      (geomPtAt x0).point.fiber.map g b = a ∧
      ∀ b' : (geomPtAt x0).point.fiber.obj V, ∃ σ : Gal x0, (galAct x0 σ).app V b = b' := by
  obtain ⟨⟨u, φ⟩, hp⟩ :=
    (Scheme.SpecToEquivOfField (geomPtAt x0).Ω U.left).symm.surjective ((geomPtAt x0).liftOf a).left
  have hp' : Spec.map φ ≫ U.left.fromSpecResidueField u = ((geomPtAt x0).liftOf a).left := hp
  have hw : Spec.map φ ≫ (U.left.fromSpecResidueField u ≫ U.hom) = (geomPtAt x0).pt := by
    rw [← Category.assoc, hp']
    exact Over.w ((geomPtAt x0).liftOf a)
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (U.left.fromSpecResidueField u ≫ U.hom) (etale_res x0 U u)
  let g : V ⟶ U := MorphismProperty.Over.homMk (U.left.fromSpecResidueField u) rfl trivial
  let b : (geomPtAt x0).point.fiber.obj V :=
    (Over.homMk (Spec.map φ) hw : CategoryTheory.Over.mk (geomPtAt x0).pt ⟶ (Scheme.Etale.forget X).obj V)
  refine ⟨V, g, b, fiber_ext _ hp', fun b' =>
    fiber_transitive x0 (L := U.left.residueField u) (U.left.fromSpecResidueField u ≫ U.hom) (etale_res x0 U u) b b'⟩

variable (E : IntermediateField (X.residueField x0) (SeparableClosure (X.residueField x0)))
  [FiniteDimensional (X.residueField x0) E]

/-- The stabilizer of the base point `specPt E` lies in the fixing subgroup of `E`. -/
theorem mem_fixingSubgroup_of_galAct {σ : Gal x0} (h : (galAct x0 σ).app _ (specPt x0 E) = specPt x0 E) :
    σ ∈ E.fixingSubgroup := by
  have h1 := congrArg (fun a => ((geomPtAt x0).liftOf a).left) h
  change galSpec x0 σ ≫ Spec.map (CommRingCat.ofHom (E.val : E →+* SeparableClosure (X.residueField x0))) =
    Spec.map (CommRingCat.ofHom (E.val : E →+* SeparableClosure (X.residueField x0))) at h1
  rw [galSpec, ← Spec.map_comp] at h1
  have h2 := Spec.map_injective h1
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro t ht
  exact congrArg (fun g => g.hom ⟨t, ht⟩) h2

/-- Transitivity on the fibre of `specObj E`. -/
theorem specObj_transitive (b : (geomPtAt x0).point.fiber.obj (specObj x0 E)) :
    ∃ σ : Gal x0, (galAct x0 σ).app _ (specPt x0 E) = b :=
  fiber_transitive x0 (L := E) _ (etale_specObj x0 E) (specPt x0 E) b

end RamanujanPetersson.EtSheaves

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

variable {X : Scheme.{u}} (x : X)

/-- **Transitivity**: over an etale `W` with a single point, `Gal x` acts transitively on the fibre of `x̄`. -/
theorem exists_galAct_eq {W : X.Etale} [Subsingleton W.left] (a a' : (geomPtAt x).point.fiber.obj W) :
    ∃ τ : Gal x, (galAct x τ).app W a = a' := by
  obtain ⟨⟨u, φ⟩, hp⟩ :=
    (Scheme.SpecToEquivOfField (geomPtAt x).Ω W.left).symm.surjective ((geomPtAt x).liftOf a).left
  obtain ⟨⟨u', φ'⟩, hp'⟩ :=
    (Scheme.SpecToEquivOfField (geomPtAt x).Ω W.left).symm.surjective ((geomPtAt x).liftOf a').left
  obtain rfl : u = u' := Subsingleton.elim _ _
  have hpA : Spec.map φ ≫ W.left.fromSpecResidueField u = ((geomPtAt x).liftOf a).left := hp
  have hpB : Spec.map φ' ≫ W.left.fromSpecResidueField u = ((geomPtAt x).liftOf a').left := hp'
  have hwA : ((geomPtAt x).liftOf a).left ≫ W.hom = (geomPtAt x).pt := Over.w ((geomPtAt x).liftOf a)
  have hwB : ((geomPtAt x).liftOf a').left ≫ W.hom = (geomPtAt x).pt := Over.w ((geomPtAt x).liftOf a')
  have keyA : (Scheme.SpecToEquivOfField (geomPtAt x).Ω X).symm
      ⟨W.hom.base u, W.hom.residueFieldMap u ≫ φ⟩ = (geomPtAt x).pt := by
    change Spec.map (W.hom.residueFieldMap u ≫ φ) ≫ X.fromSpecResidueField (W.hom.base u) = _
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc]
    exact (congrArg (· ≫ W.hom) hpA).trans hwA
  have keyB : (Scheme.SpecToEquivOfField (geomPtAt x).Ω X).symm
      ⟨W.hom.base u, W.hom.residueFieldMap u ≫ φ'⟩ = (geomPtAt x).pt := by
    change Spec.map (W.hom.residueFieldMap u ≫ φ') ≫ X.fromSpecResidueField (W.hom.base u) = _
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc]
    exact (congrArg (· ≫ W.hom) hpB).trans hwB
  have hpt : (Scheme.SpecToEquivOfField (geomPtAt x).Ω X) (geomPtAt x).pt =
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x)))⟩ :=
    (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).apply_symm_apply _
  have k2A : (⟨W.hom.base u, W.hom.residueFieldMap u ≫ φ⟩ :
      Σ y : X, X.residueField y ⟶ CommRingCat.of (geomPtAt x).Ω) =
      (Scheme.SpecToEquivOfField (geomPtAt x).Ω X) (geomPtAt x).pt := by
    rw [← keyA, Equiv.apply_symm_apply]
  have k2B : (⟨W.hom.base u, W.hom.residueFieldMap u ≫ φ'⟩ :
      Σ y : X, X.residueField y ⟶ CommRingCat.of (geomPtAt x).Ω) =
      (Scheme.SpecToEquivOfField (geomPtAt x).Ω X) (geomPtAt x).pt := by
    rw [← keyB, Equiv.apply_symm_apply]
  have k3A := k2A.trans hpt
  have k3B := k2B.trans hpt
  obtain ⟨e, -⟩ := Scheme.SpecToEquivOfField_eq_iff.1 k3A
  have e' : W.hom.base u = x := e
  subst e'
  have hA : W.hom.residueFieldMap u ≫ φ = CommRingCat.ofHom (algebraMap (X.residueField (W.hom.base u))
      (SeparableClosure (X.residueField (W.hom.base u)))) := eq_of_heq (Sigma.mk.inj_iff.mp k3A).2
  have hB : W.hom.residueFieldMap u ≫ φ' = CommRingCat.ofHom (algebraMap (X.residueField (W.hom.base u))
      (SeparableClosure (X.residueField (W.hom.base u)))) := eq_of_heq (Sigma.mk.inj_iff.mp k3B).2
  let _ : Algebra (X.residueField (W.hom.base u)) (W.left.residueField u) :=
    (W.hom.residueFieldMap u).hom.toAlgebra
  let f : W.left.residueField u →ₐ[X.residueField (W.hom.base u)]
      SeparableClosure (X.residueField (W.hom.base u)) :=
    { toRingHom := φ.hom
      commutes' := fun r => congrArg (fun g => g.hom r) hA }
  let f' : W.left.residueField u →ₐ[X.residueField (W.hom.base u)]
      SeparableClosure (X.residueField (W.hom.base u)) :=
    { toRingHom := φ'.hom
      commutes' := fun r => congrArg (fun g => g.hom r) hB }
  obtain ⟨τ, hτ⟩ := exists_conj f f'
  refine ⟨τ, fiber_ext _ ?_⟩
  rw [galAct_left, ← hpA, ← hpB]
  have hc : φ ≫ CommRingCat.ofHom (τ : SeparableClosure (X.residueField (W.hom.base u)) →+*
      SeparableClosure (X.residueField (W.hom.base u))) = φ' := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact hτ t
  have hS : galSpec (W.hom.base u) τ ≫ Spec.map φ = Spec.map φ' :=
    (Spec.map_comp φ _).symm.trans (congrArg Spec.map hc)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.left.fromSpecResidueField u) hS)

section Phi

variable {U : Scheme.{u}} (g : X ⟶ U) (V : U.Etale) {B : CommRingCat.{u}} (e : V.left ⟶ Spec B)

/-- `phi (σ a) = σ ∘ phi a`. -/
theorem phi_galAct (σ : Gal x) (a : (geomPtAt x).point.fiber.obj ((etPull g).obj V)) :
    phi x g V e ((galAct x σ).app _ a) =
      phi x g V e a ≫ CommRingCat.ofHom (σ : SeparableClosure (X.residueField x) →+*
        SeparableClosure (X.residueField x)) := by
  apply Spec.map_injective
  refine (map_phi x g V e _).trans ?_
  refine (congrArg (· ≫ pullback.fst V.hom g ≫ e) (galAct_left x σ _ a)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (galSpec x σ ≫ ·) (map_phi x g V e a).symm).trans ?_
  exact Spec.map_comp _ _ |>.symm

theorem phi_galAct_apply (σ : Gal x) (a : (geomPtAt x).point.fiber.obj ((etPull g).obj V)) (c : B) :
    (phi x g V e ((galAct x σ).app _ a)).hom c = σ ((phi x g V e a).hom c) :=
  congrArg (fun f => f.hom c) (phi_galAct x g V e σ a)

/-- `galSpec σ ≫ L = L` for a lift `L` whose ring map to `B` is fixed by `σ`. -/
theorem galSpec_comp_eq [Mono e] (σ : Gal x) (L : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ pullback V.hom g)
    (hw : L ≫ pullback.snd V.hom g = (geomPtAt x).pt)
    (hc : Spec.preimage (L ≫ pullback.fst V.hom g ≫ e) ≫ CommRingCat.ofHom (σ : SeparableClosure
      (X.residueField x) →+* SeparableClosure (X.residueField x)) = Spec.preimage (L ≫ pullback.fst V.hom g ≫ e)) :
    galSpec x σ ≫ L = L := by
  have h1 : ((galSpec x σ ≫ L) ≫ pullback.fst V.hom g) ≫ e = (L ≫ pullback.fst V.hom g) ≫ e :=
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      ((congrArg (galSpec x σ ≫ ·) (Spec.map_preimage (L ≫ pullback.fst V.hom g ≫ e)).symm).trans
        ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map hc).trans
          ((Spec.map_preimage _).trans (Category.assoc _ _ _).symm))))
  refine pullback.hom_ext ((cancel_mono e).1 h1) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (galSpec x σ ≫ ·) hw).trans ((galSpec_comp x σ).trans hw.symm))

/-- **Stabiliser**: if `σ ∘ phi a = phi a` (and `e` is a monomorphism) then `σ` fixes `a`. -/
theorem galAct_eq_of_phi [Mono e] (σ : Gal x) (a : (geomPtAt x).point.fiber.obj ((etPull g).obj V))
    (h : ∀ c, σ ((phi x g V e a).hom c) = (phi x g V e a).hom c) : (galAct x σ).app _ a = a := by
  have hc : phi x g V e a ≫ CommRingCat.ofHom (σ : SeparableClosure (X.residueField x) →+*
      SeparableClosure (X.residueField x)) = phi x g V e a := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact h t
  exact fiber_ext _ ((galAct_left x σ _ a).trans
    (galSpec_comp_eq x g V e σ _ (Over.w ((geomPtAt x).liftOf a)) hc))

end Phi

end RamanujanPetersson.EtCompact.FibPt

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

/-- The orbit relation of `Gal x0` on the fibre over `W`. -/
def orbSetoid (W : X.Etale) : Setoid ((geomPtAt x0).point.fiber.obj W) where
  r a b := ∃ σ : Gal x0, (galAct x0 σ).app W a = b
  iseqv := ⟨fun a => ⟨1, galAct_one x0 W a⟩,
    fun {a b} ⟨σ, h⟩ => ⟨σ⁻¹, by rw [← h, ← galAct_mul, inv_mul_cancel, galAct_one]⟩,
    fun {a b c} ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨τ * σ, by rw [galAct_mul, h, h']⟩⟩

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

theorem galAct_fmap {B B' : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B] [CommRing B'] [Algebra A B']
    [Algebra.Etale A B'] (h : B →ₐ[A] B') (σ : Gal (x0 A)) (a : Fib A B') :
    (galAct (x0 A) σ).app _ (fmap A h a) = fmap A h ((galAct (x0 A) σ).app _ a) :=
  fiber_ext _ ((galAct_left (x0 A) σ _ (fmap A h a)).trans (Category.assoc _ _ _).symm)

section Sheaves

end Sheaves

end RamanujanPetersson.EtCompact.LT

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

/-- **Transitivity on a fibre**: two lifts of `geomPtAt x` to an etale `W` with the same centre differ by a Galois
element. -/
theorem exists_galAct_eq (W : X.Etale) (a b : (geomPtAt x).point.fiber.obj W)
    (hab : ((geomPtAt x).liftOf a).left (IsLocalRing.closedPoint (SeparableClosure (X.residueField x))) =
      ((geomPtAt x).liftOf b).left (IsLocalRing.closedPoint (SeparableClosure (X.residueField x)))) :
    ∃ σ : Gal x, (galAct x σ).app W a = b := by
  obtain ⟨σ, hσ⟩ := exists_galSpec_comp x W.hom ((geomPtAt x).liftOf a).left ((geomPtAt x).liftOf b).left
    (Over.w ((geomPtAt x).liftOf a)) (Over.w ((geomPtAt x).liftOf b)) hab
  exact ⟨σ, fiber_ext _ ((galAct_left x σ W a).trans hσ)⟩

end Trans

end RamanujanPetersson.EtSheaves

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

/-- **One generic prime near `q`**: some `f ∉ q` is outside at most one prime over `(0)`. -/
theorem exists_away (P : StandardEtalePresentation B S) [IsNoetherianRing S] (q : Ideal S) [q.IsPrime] :
    ∃ f ∉ q, ∀ p₁ p₂ : Ideal S, p₁.IsPrime → p₂.IsPrime → f ∉ p₁ → f ∉ p₂ →
      p₁.comap (algebraMap B S) = ⊥ → p₂.comap (algebraMap B S) = ⊥ → p₁ = p₂ := by
  let s : Finset (Ideal S) := (minimalPrimes.finite_of_isNoetherianRing S).toFinset
  have hs : ∀ p ∈ minimalPrimes S, p ∈ s := fun p hp => (Set.Finite.mem_toFinset _).2 hp
  refine ⟨∏ p ∈ s, sep q p, fun h => ?_, fun p₁ p₂ h₁ h₂ hf₁ hf₂ h₁0 h₂0 => ?_⟩
  · obtain ⟨p, -, hp⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact sep_notMem q p hp
  · exact Unibranch.unibranch P (le_of_notMem P q s hs p₁ hf₁ h₁0) (le_of_notMem P q s hs p₂ hf₂ h₂0) h₁0 h₂0

/-- **The same on `Spec S_f`**: at most one point of `Spec S_f` lies over the generic point of `Spec B`. -/
theorem exists_away_uniq (P : StandardEtalePresentation B S) [IsNoetherianRing S] (q : Ideal S) [q.IsPrime] :
    ∃ f ∉ q, ∀ P₁ P₂ : PrimeSpectrum (Localization.Away f),
      P₁.asIdeal.comap (algebraMap B (Localization.Away f)) = ⊥ →
      P₂.asIdeal.comap (algebraMap B (Localization.Away f)) = ⊥ → P₁ = P₂ := by
  obtain ⟨f, hfq, hf⟩ := exists_away P q
  refine ⟨f, hfq, fun P₁ P₂ h₁ h₂ => ?_⟩
  have hnm : ∀ Q : PrimeSpectrum (Localization.Away f), f ∉ Q.asIdeal.comap (algebraMap S _) := fun Q h =>
    Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 h) (IsLocalization.Away.algebraMap_isUnit f))
  have hc : ∀ Q : PrimeSpectrum (Localization.Away f),
      Q.asIdeal.comap (algebraMap B (Localization.Away f)) = ⊥ →
      (Q.asIdeal.comap (algebraMap S (Localization.Away f))).comap (algebraMap B S) = ⊥ := fun Q h => by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact h
  apply PrimeSpectrum.localization_comap_injective (Localization.Away f) (Submonoid.powers f)
  apply PrimeSpectrum.ext
  exact hf _ _ (Ideal.comap_isPrime _ _) (Ideal.comap_isPrime _ _) (hnm P₁) (hnm P₂) (hc P₁ h₁) (hc P₂ h₂)

end RamanujanPetersson.EtSheaves.GenChart

end

end

-- ===== S4.Def_RP_EtSheaves_ChartAlg =====
section

/-!
# S4-EtSheaves, O10f part e1: etale charts with one generic point (algebra)

Let `A` be a noetherian integrally closed domain, `R` an etale `A`-algebra and `q` a prime of `R`. There are
`f₀ ∈ R` and `f₁ ∈ R_{f₀}` such that `Spec (R_{f₀})_{f₁}` contains a point over `q` and at most one point over the
generic point of `Spec A` (`exists_chartAlg`): `f₀` makes `R_{f₀}` standard etale (`IsEtaleAt.exists_isStandardEtale`)
and `f₁` comes from `GenChart.exists_away_uniq`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtSheaves.ChartAlg

variable {A R : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  [CommRing R] [Algebra A R] [Algebra.Etale A R]

/-- **Etale charts with one generic point**, algebraic form. -/
theorem exists_chartAlg (q : Ideal R) [q.IsPrime] :
    ∃ (f₀ : R) (f₁ : Localization.Away f₀) (P₀ : PrimeSpectrum (Localization.Away f₁)),
      (P₀.asIdeal.comap (algebraMap (Localization.Away f₀) (Localization.Away f₁))).comap
        (algebraMap R (Localization.Away f₀)) = q ∧
      ∀ P₁ P₂ : PrimeSpectrum (Localization.Away f₁),
        ((P₁.asIdeal.comap (algebraMap (Localization.Away f₀) (Localization.Away f₁))).comap
          (algebraMap R (Localization.Away f₀))).comap (algebraMap A R) = ⊥ →
        ((P₂.asIdeal.comap (algebraMap (Localization.Away f₀) (Localization.Away f₁))).comap
          (algebraMap R (Localization.Away f₀))).comap (algebraMap A R) = ⊥ → P₁ = P₂ := by
  have : Algebra.IsEtaleAt A q := Algebra.FormallyEtale.comp A R (Localization.AtPrime q)
  obtain ⟨f₀, hf₀, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) q
  have hdisj : Disjoint (Submonoid.powers f₀ : Set R) q :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hf₀
  have hq' : (q.map (algebraMap R (Localization.Away f₀))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f₀) _ q ‹_› hdisj
  have h1 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f₀) (Localization.Away f₀)
    ‹q.IsPrime› hdisj
  rw [Ideal.under] at h1
  let P := hstd.nonempty_standardEtalePresentation.some
  have : IsNoetherianRing (Localization.Away f₀) := GenChart.isNoetherianRing P
  obtain ⟨f₁, hf₁, huniq⟩ := GenChart.exists_away_uniq P (q.map (algebraMap R (Localization.Away f₀)))
  have hdisj' : Disjoint (Submonoid.powers f₁ : Set (Localization.Away f₀))
      (q.map (algebraMap R (Localization.Away f₀))) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hf₁
  have h2 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f₁) (Localization.Away f₁) hq' hdisj'
  rw [Ideal.under] at h2
  refine ⟨f₀, f₁, ⟨(q.map (algebraMap R (Localization.Away f₀))).map (algebraMap _ (Localization.Away f₁)),
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f₁) _ _ hq' hdisj'⟩, ?_,
    fun P₁ P₂ e₁ e₂ => huniq P₁ P₂ ?_ ?_⟩
  · change (((q.map (algebraMap R (Localization.Away f₀))).map _).comap _).comap _ = q
    rw [h2, h1]
  · rw [IsScalarTower.algebraMap_eq A (Localization.Away f₀) (Localization.Away f₁), ← Ideal.comap_comap,
      IsScalarTower.algebraMap_eq A R (Localization.Away f₀), ← Ideal.comap_comap]
    exact e₁
  · rw [IsScalarTower.algebraMap_eq A (Localization.Away f₀) (Localization.Away f₁), ← Ideal.comap_comap,
      IsScalarTower.algebraMap_eq A R (Localization.Away f₀), ← Ideal.comap_comap]
    exact e₂

end RamanujanPetersson.EtSheaves.ChartAlg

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

/-- **Over a field, evaluation on the stalk of `skyG(M)` is surjective** when `M` is a discrete Galois module. -/
theorem evG_surjective (hρ : ∀ m : M, ∃ H : Subgroup (Gal x0), IsOpen (H : Set (Gal x0)) ∧ ∀ σ ∈ H, ρ σ m = m) :
    Function.Surjective (evG (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ)).hom := by
  intro m
  obtain ⟨H, hHo, hH⟩ := hρ m
  obtain ⟨E, hE, hEH⟩ := (krullTopology_mem_nhds_one_iff (X.residueField x0)
    (SeparableClosure (X.residueField x0)) (H : Set (Gal x0))).1 (hHo.mem_nhds H.one_mem)
  have stab : ∀ g h : Gal x0, (galAct x0 g).app _ (specPt x0 E) = (galAct x0 h).app _ (specPt x0 E) →
      ρ g m = ρ h m := by
    intro g h e
    have h1 : (galAct x0 (h⁻¹ * g)).app _ (specPt x0 E) = specPt x0 E := by
      rw [galAct_mul, e, ← galAct_mul, inv_mul_cancel, galAct_one]
    have h2 : h⁻¹ * g ∈ H := hEH (mem_fixingSubgroup_of_galAct x0 E h1)
    calc ρ g m = ρ (h * (h⁻¹ * g)) m := by rw [mul_inv_cancel_left]
      _ = ρ h (ρ (h⁻¹ * g) m) := by rw [map_mul, Module.End.mul_apply]
      _ = ρ h m := by rw [hH _ h2]
  choose τ hτ using specObj_transitive x0 E
  let β : (geomPtAt x0).point.fiber.obj (specObj x0 E) → M := fun b => ρ (τ b) m
  have hβ : β ∈ eqSub (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ) (specObj x0 E) := by
    refine (mem_eqSub _ _ _ _ _).2 fun σ b => ?_
    change ρ (τ ((galAct x0 σ).app _ b)) m = ρ σ (ρ (τ b) m)
    rw [stab (τ ((galAct x0 σ).app _ b)) (σ * τ b) (by rw [hτ, galAct_mul, hτ]), map_mul,
      Module.End.mul_apply]
  refine ⟨((geomPtAt x0).point.toPresheafFiber (specObj x0 E) (specPt x0 E)
    (skyPre (geomPtAt x0).point (galAct x0) Λ (fun σ => ρ σ))).hom ⟨β, hβ⟩, ?_⟩
  refine (evG_germ _ _ Λ _ _ _ _).trans ?_
  change ρ (τ (specPt x0 E)) m = m
  rw [stab (τ (specPt x0 E)) 1 (by rw [hτ, galAct_one]), map_one, Module.End.one_apply]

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

/-- The Cech cosimplicial module `n ↦ (Φ.skyscraperPresheaf M)(N_n)` of `f`. -/
def skyCech : CosimplicialObject (ModuleCat.{w} Λ) :=
  (Arrow.mk f).cechNerve.rightOp ⋙ Φ.skyscraperPresheaf M

omit [LocallySmall.{w} C] in
theorem sky_δ_π {n : ℕ} (i : Fin (n + 2))
    (b : Φ.fiber.obj (widePullback W (fun _ : Fin (n + 2) => V) (fun _ => f))) :
    CosimplicialObject.δ (skyCech Φ M f) i ≫ Limits.Pi.π (fun _ => M) b =
      Limits.Pi.π (fun _ => M) (Φ.fiber.map ((Arrow.mk f).cechNerve.δ i) b) :=
  (Limits.Pi.map'_comp_π _ _ b).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- The extra codegeneracies of the Cech cosimplicial module of a skyscraper presheaf. -/
def skyCodeg (σ : Φ.fiber.obj W → Φ.fiber.obj V) (hσ : ∀ w, Φ.fiber.map f (σ w) = w) :
    ExtraCodeg (skyCech Φ M f) where
  h n := Limits.Pi.lift (fun a : Φ.fiber.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f)) =>
    Limits.Pi.π (fun _ => M) (cons (P := Φ.fiber) (f := f) σ hσ a))
  h_δ₀ n := by
    refine Limits.Pi.hom_ext _ _ fun a => ?_
    rw [Category.assoc, Limits.Pi.lift_π, sky_δ_π, δ_zero_cons, Category.id_comp]
    rfl
  h_δ_succ n j := by
    refine Limits.Pi.hom_ext _ _ fun a => ?_
    rw [Category.assoc, Limits.Pi.lift_π, sky_δ_π, δ_succ_cons, Category.assoc, sky_δ_π]
    exact (Limits.Pi.lift_π
      (fun b : Φ.fiber.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f)) =>
        Limits.Pi.π (fun _ => M) (cons (P := Φ.fiber) (f := f) σ hσ b))
      (Φ.fiber.map ((Arrow.mk f).cechNerve.δ j) a)).symm

variable {ι : Type w} (Φs : ι → GrothendieckTopology.Point.{w} J) (Ms : ι → ModuleCat.{w} Λ)

/-- The Cech cosimplicial module of the product sheaf `∏ᵢ (Φs i).skyscraperSheaf (Ms i)` is the product of the
Cech cosimplicial modules of the factors. -/
def godCechIso :
    (Arrow.mk f).cechNerve.rightOp ⋙ (∏ᶜ fun i => (Φs i).skyscraperSheaf (Ms i)).obj ≅
      ∏ᶜ fun i => (Arrow.mk f).cechNerve.rightOp ⋙ (Φs i).skyscraperPresheaf (Ms i) :=
  Functor.isoWhiskerLeft _
      (PreservesProduct.iso (sheafToPresheaf J (ModuleCat.{w} Λ))
        (fun i => (Φs i).skyscraperSheaf (Ms i))) ≪≫
    PreservesProduct.iso ((Functor.whiskeringLeft _ _ _).obj (Arrow.mk f).cechNerve.rightOp)
      (fun i => (Φs i).skyscraperPresheaf (Ms i))

end Sky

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

variable {X : Scheme.{u}}

variable (x : X)

/-- Two fibre points over the same point are conjugate under `Gal x`. -/
theorem exists_galAct_eq_of_pt {W : X.Etale} (a a' : (geomPtAt x).point.fiber.obj W)
    (h : fpt x a = fpt x a') :
    ∃ τ : Gal x, (galAct x τ).app W a = a' := by
  obtain ⟨⟨u, φ⟩, hp⟩ :=
    (Scheme.SpecToEquivOfField (geomPtAt x).Ω W.left).symm.surjective ((geomPtAt x).liftOf a).left
  obtain ⟨⟨u', φ'⟩, hp'⟩ :=
    (Scheme.SpecToEquivOfField (geomPtAt x).Ω W.left).symm.surjective ((geomPtAt x).liftOf a').left
  have hu : fpt x a = u := by
    refine (congrArg (fun f : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ W.left =>
      f (default : Spec (CommRingCat.of (geomPtAt x).Ω))) hp.symm).trans ?_
    change (Spec.map φ ≫ W.left.fromSpecResidueField u) default = u
    rw [Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply u _
  have hu' : fpt x a' = u' := by
    refine (congrArg (fun f : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ W.left =>
      f (default : Spec (CommRingCat.of (geomPtAt x).Ω))) hp'.symm).trans ?_
    change (Spec.map φ' ≫ W.left.fromSpecResidueField u') default = u'
    rw [Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply u' _
  obtain rfl : u = u' := hu.symm.trans (h.trans hu')
  have hpA : Spec.map φ ≫ W.left.fromSpecResidueField u = ((geomPtAt x).liftOf a).left := hp
  have hpB : Spec.map φ' ≫ W.left.fromSpecResidueField u = ((geomPtAt x).liftOf a').left := hp'
  have hwA : ((geomPtAt x).liftOf a).left ≫ W.hom = (geomPtAt x).pt := Over.w ((geomPtAt x).liftOf a)
  have hwB : ((geomPtAt x).liftOf a').left ≫ W.hom = (geomPtAt x).pt := Over.w ((geomPtAt x).liftOf a')
  have keyA : (Scheme.SpecToEquivOfField (geomPtAt x).Ω X).symm
      ⟨W.hom.base u, W.hom.residueFieldMap u ≫ φ⟩ = (geomPtAt x).pt := by
    change Spec.map (W.hom.residueFieldMap u ≫ φ) ≫ X.fromSpecResidueField (W.hom.base u) = _
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc]
    exact (congrArg (· ≫ W.hom) hpA).trans hwA
  have keyB : (Scheme.SpecToEquivOfField (geomPtAt x).Ω X).symm
      ⟨W.hom.base u, W.hom.residueFieldMap u ≫ φ'⟩ = (geomPtAt x).pt := by
    change Spec.map (W.hom.residueFieldMap u ≫ φ') ≫ X.fromSpecResidueField (W.hom.base u) = _
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc]
    exact (congrArg (· ≫ W.hom) hpB).trans hwB
  have hpt : (Scheme.SpecToEquivOfField (geomPtAt x).Ω X) (geomPtAt x).pt =
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x)))⟩ :=
    (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).apply_symm_apply _
  have k2A : (⟨W.hom.base u, W.hom.residueFieldMap u ≫ φ⟩ :
      Σ y : X, X.residueField y ⟶ CommRingCat.of (geomPtAt x).Ω) =
      (Scheme.SpecToEquivOfField (geomPtAt x).Ω X) (geomPtAt x).pt := by
    rw [← keyA, Equiv.apply_symm_apply]
  have k2B : (⟨W.hom.base u, W.hom.residueFieldMap u ≫ φ'⟩ :
      Σ y : X, X.residueField y ⟶ CommRingCat.of (geomPtAt x).Ω) =
      (Scheme.SpecToEquivOfField (geomPtAt x).Ω X) (geomPtAt x).pt := by
    rw [← keyB, Equiv.apply_symm_apply]
  have k3A := k2A.trans hpt
  have k3B := k2B.trans hpt
  obtain ⟨e, -⟩ := Scheme.SpecToEquivOfField_eq_iff.1 k3A
  have e' : W.hom.base u = x := e
  subst e'
  have hA : W.hom.residueFieldMap u ≫ φ = CommRingCat.ofHom (algebraMap (X.residueField (W.hom.base u))
      (SeparableClosure (X.residueField (W.hom.base u)))) := eq_of_heq (Sigma.mk.inj_iff.mp k3A).2
  have hB : W.hom.residueFieldMap u ≫ φ' = CommRingCat.ofHom (algebraMap (X.residueField (W.hom.base u))
      (SeparableClosure (X.residueField (W.hom.base u)))) := eq_of_heq (Sigma.mk.inj_iff.mp k3B).2
  let _ : Algebra (X.residueField (W.hom.base u)) (W.left.residueField u) :=
    (W.hom.residueFieldMap u).hom.toAlgebra
  let f : W.left.residueField u →ₐ[X.residueField (W.hom.base u)]
      SeparableClosure (X.residueField (W.hom.base u)) :=
    { toRingHom := φ.hom
      commutes' := fun r => congrArg (fun g => g.hom r) hA }
  let f' : W.left.residueField u →ₐ[X.residueField (W.hom.base u)]
      SeparableClosure (X.residueField (W.hom.base u)) :=
    { toRingHom := φ'.hom
      commutes' := fun r => congrArg (fun g => g.hom r) hB }
  obtain ⟨τ, hτ⟩ := FibPt.exists_conj f f'
  refine ⟨τ, fiber_ext _ ?_⟩
  rw [galAct_left, ← hpA, ← hpB]
  have hc : φ ≫ CommRingCat.ofHom (τ : SeparableClosure (X.residueField (W.hom.base u)) →+*
      SeparableClosure (X.residueField (W.hom.base u))) = φ' := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact hτ t
  have hS : galSpec (W.hom.base u) τ ≫ Spec.map φ = Spec.map φ' :=
    (Spec.map_comp φ _).symm.trans (congrArg Spec.map hc)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.left.fromSpecResidueField u) hS)

end Fib

section Germ

end Germ

end RamanujanPetersson.EtCompact.Cech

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

theorem presB_shortExact (R : D ⥤ C) (N : D) : (presB R N).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)

variable [R.PreservesZeroMorphisms]

include adj in
theorem presI_exact (N : D) : (presI R N).Exact := by
  have := plim adj
  exact (injPres_shortExact N).exact.map_of_mono_of_preservesKernel R inferInstance inferInstance

variable [L.PreservesMonomorphisms]

variable {A : C} {B : D} (eAB : L.obj A ≅ B)

variable [HasExt.{w} C] [HasExt.{w} D]

include adj in
/-- `0 → R N → R I → R (I/N) → 0` is short exact when `R1 R N = 0`. -/
theorem push_injPres_shortExact (N : D) (hR : IsZero (R1 R N)) : (presI R N).ShortExact where
  exact := presI_exact adj N
  mono_f := by
    have := plim adj
    exact R.map_mono (Injective.ι N)
  epi_g := Preadditive.epi_of_cokernel_zero (hR.eq_of_tgt _ _)

end LerayG

open RamanujanPetersson.EtSheaves

universe u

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

theorem godSC_shortExact (F : EtSh Λ Y) : (godSC Λ F).ShortExact :=
  cokSC_shortExact (godι Λ F)

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_R2Gen =====
section

/-!
# S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)

`Y ≅ Spec κ(y0)`, `g : Y ⟶ Z` any morphism, `HypL ℓ (Gal y0)`, `ℓ^k = 0` in `Λ`.

* `exists_open_stab`, `stab`, `stab_isOpen`: stabilisers of fibre points are open subgroups of `Gal y0`;
* **`app_surjective`**: `I(W) → (I/Qt M)(W)` is surjective for every étale `W → Y` (lift the germs with
  `PtSub.lift_fixed_sub` + `PtSub.coboundary_of_coker_sub` for `H = stab a`, glue with
  `GalLift.exists_lift_of_fixed`), i.e. `H¹(W, Qt M) = 0`;
* **`isZero_R1_qt`**: `R¹g_*(Qt M) = 0` (`≅ R²g_* M`): `g_*` of `I → I/Qt M` is surjective on sections;
* **`isZero_R1_qt_of_C1`**: the same at `Spec κ(y)` for a `C₁` residue field with a primitive `ℓ`-th root of 1.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Topology

noncomputable section

namespace RamanujanPetersson.EtCompact.R2Gen

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

universe u

section Stab

variable {X : Scheme.{u}} (x : X)

/-- **The stabiliser of a fibre point contains an open subgroup.** -/
theorem exists_open_stab (U : X.Etale) (a : (geomPtAt x).point.fiber.obj U) :
    ∃ H : Subgroup (Gal x), IsOpen (H : Set (Gal x)) ∧ ∀ σ ∈ H, (galAct x σ).app U a = a := by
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
  refine fiber_ext _ ?_
  rw [galAct_left]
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

/-- The stabiliser of a fibre point. -/
def stab (U : X.Etale) (a : (geomPtAt x).point.fiber.obj U) : Subgroup (Gal x) where
  carrier := {σ | (galAct x σ).app U a = a}
  mul_mem' {σ τ} hσ hτ := by
    show (galAct x (σ * τ)).app U a = a
    rw [galAct_mul, show (galAct x τ).app U a = a from hτ, show (galAct x σ).app U a = a from hσ]
  one_mem' := galAct_one x U a
  inv_mem' {σ} hσ := by
    show (galAct x σ⁻¹).app U a = a
    conv_lhs => rw [← show (galAct x σ).app U a = a from hσ]
    rw [← galAct_mul, inv_mul_cancel, galAct_one]

theorem stab_isOpen (U : X.Etale) (a : (geomPtAt x).point.fiber.obj U) : IsOpen (stab x U a : Set (Gal x)) := by
  obtain ⟨H, hH, hHs⟩ := exists_open_stab x U a
  exact Subgroup.isOpen_mono (fun σ hσ => hHs σ hσ) hH

end Stab

section Field

end Field

end RamanujanPetersson.EtCompact.R2Gen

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

/-- `σ` fixes the fibre point of `S ⊆ Ω` iff it fixes `S` pointwise (one direction). -/
theorem fix_of_galAct (S : Subalgebra A (SeparableClosure (κ0 A))) [Algebra.Etale A S] (ρ : Gal (x0 A))
    (hρ : (galAct (x0 A) ρ).app _ (fibOf S.val) = fibOf S.val) (s : SeparableClosure (κ0 A)) (hs : s ∈ S) :
    ρ s = s := by
  have h := FibPt.phi_galAct_apply (x0 A) (gen A) (specEt A S) (𝟙 _) ρ (fibOf S.val) ⟨s, hs⟩
  rw [hρ] at h
  have e : (FibPt.phi (x0 A) (gen A) (specEt A S) (𝟙 _) (fibOf S.val)).hom ⟨s, hs⟩ = s :=
    congrArg (fun f => f.hom ⟨s, hs⟩) (phi_fibOf S.val)
  rw [e] at h
  exact h.symm

end RamanujanPetersson.EtCompact.GenStalk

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

/-- The stabiliser of a fibre point. -/
def stab {W : (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))).Etale}
    (a : (geomPtAt (x0 A)).point.fiber.obj W) : Subgroup (Gal (x0 A)) where
  carrier := {σ | (galAct (x0 A) σ).app W a = a}
  mul_mem' {σ τ} hσ hτ := by
    have h1 : (galAct (x0 A) σ).app W a = a := hσ
    have h2 : (galAct (x0 A) τ).app W a = a := hτ
    show (galAct (x0 A) (σ * τ)).app W a = a
    rw [galAct_mul, h2, h1]
  one_mem' := galAct_one (x0 A) W a
  inv_mem' {σ} hσ := by
    have h : (galAct (x0 A) σ).app W a = a := hσ
    show (galAct (x0 A) σ⁻¹).app W a = a
    conv_lhs => rw [← h]
    rw [← galAct_mul, inv_mul_cancel, galAct_one]

end RamanujanPetersson.EtCompact.KDecAt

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

/-- **The geometric class group is `l`-divisible** (`k̄ = alg. closure of KF in Ω`, `F̄ = Fun · k̄`). -/
theorem classGroup_fbar (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
    [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]
    (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
    (c : ClassGroup (Rfin (JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)))
      (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))))) :
    ∃ c', c' ^ l = c := by
  have hk := PicDescent.constField_K E (Fun E α)
  have hdiv := CupDuality.pic0K_divisible (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) hk l
    (not_dvd_card E α l hl) 1
  exact ClDiv.classGroup_pow_surj (fun x hx => by simpa using hdiv x hx) c

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc4 =====
section

/-!
# S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`

* `eLF : L ≃+* F̄` and the coercion lemmas `coe_algebraMap_L`, `coe_eLF`, `coe_X`;
  `comp_eq` and `classGroup_div` (the `l`-divisibility of `ClassGroup (integralClosure k[X] L)`) are in `Desc5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Final

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

/-- `L ≃ F̄` (the same elements of `Ω`). -/
def eLF (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (hL : L = (RatFunc k)⟮α⟯) :
    L ≃+* JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) where
  toFun z := ⟨z.1, (mem_Fbar_iff (Fp := Fp) E α L hL z.1).2 z.2⟩
  invFun z := ⟨z.1, (mem_Fbar_iff (Fp := Fp) E α L hL z.1).1 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem coe_eLF (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (hL : L = (RatFunc k)⟮α⟯)
    (z : L) : ((eLF (Fp := Fp) E α L hL z : JacFrob.Fbar (constField E (Fun E α)) (Fun E α)
      (AlgebraicClosure (RatFunc k))) : AlgebraicClosure (RatFunc k)) = z := rfl

end Final

end Main

end RamanujanPetersson.EtArtinVan.Desc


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

theorem indMap_app (U : (SX A).Etale) (s : (FV C Λ (indRep (C := C) (V := V) Λ)).obj.obj (op U)) :
    ((indMap (C := C) (V := V) Λ).hom.app (op U)).hom s = cpt Λ (pU (C := C) U) 1 s.1 := rfl

theorem indMap_bijective (U : (SX A).Etale) :
    Function.Bijective ((indMap (C := C) (V := V) Λ).hom.app (op U)).hom := by
  constructor
  · intro s s' h
    rw [indMap_app, indMap_app] at h
    have hs := (mem_FV_ind Λ U s.1).1 s.2
    have hs' := (mem_FV_ind Λ U s'.1).1 s'.2
    refine Subtype.ext (cpt_ext Λ (pU (C := C) U) fun τ => ?_)
    have e1 : cpt Λ (pU (C := C) U) τ s.1 =
        ((VX A Λ V).obj.map (tE C τ U).op).hom (cpt Λ (pU (C := C) U) 1 s.1) := by
      rw [hs τ 1, mul_one]
    have e2 : cpt Λ (pU (C := C) U) τ s'.1 =
        ((VX A Λ V).obj.map (tE C τ U).op).hom (cpt Λ (pU (C := C) U) 1 s'.1) := by
      rw [hs' τ 1, mul_one]
    rw [e1, e2, h]
  · intro t
    change (VX A Λ V).obj.obj (op (pU (C := C) U)) at t
    obtain ⟨s, hs⟩ := (cpt_bijective (C := C) (V := V) Λ (pU (C := C) U)).2
      (fun τ => ((VX A Λ V).obj.map (tE C τ U).op).hom t)
    have hc : ∀ τ, cpt Λ (pU (C := C) U) τ s = ((VX A Λ V).obj.map (tE C τ U).op).hom t :=
      fun τ => congrFun hs τ
    have hmem : s ∈ eqSecSub (SV C Λ (C.G → V)) (aS C Λ (C.G → V))
        (bS C Λ (indRep (C := C) (V := V) Λ)) U := by
      refine (mem_FV_ind Λ U s).2 fun σ τ => ?_
      rw [hc, hc]
      exact (map_map_apply (VX A Λ V) (tE C τ U) (tE C σ U) t).trans
        (congrArg (fun f => ((VX A Λ V).obj.map f.op).hom t) (tE_mul σ τ U))
    refine ⟨⟨s, hmem⟩, ?_⟩
    show cpt Λ (pU (C := C) U) 1 s = t
    rw [hc, tE_one, op_id, CategoryTheory.Functor.map_id]
    rfl

end RamanujanPetersson.EtArtinVan.Lisse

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

theorem fibAct_bijective (y : SX A) (l : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ SY C)
    (hl : l ≫ pr C = (geomPtAt y).pt) : Function.Bijective (fibAct C y l hl) := by
  obtain ⟨γ, rfl⟩ : ∃ γ, Spec.map γ = l := ⟨_, Spec.map_preimage l⟩
  constructor
  · intro σ τ h
    have h1 : Spec.map γ ≫ act C σ = Spec.map γ ≫ act C τ :=
      congrArg (fun t : (geomPtAt y).point.fiber.obj (prEt C) => t.left) h
    rw [act, act, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h1
    refine eq_of_comp_eq C γ.hom ?_
    have h2 := congrArg CommRingCat.Hom.hom h1
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using h2
  · intro t
    have ht : t.left ≫ pr C = (geomPtAt y).pt := Over.w t
    obtain ⟨β, hβ⟩ : ∃ β, Spec.map β = t.left := ⟨_, Spec.map_preimage t.left⟩
    have hA : γ.hom.comp (algebraMap A C.B) = β.hom.comp (algebraMap A C.B) := by
      have h0 : Spec.map γ ≫ pr C = Spec.map β ≫ pr C := by
        rw [hl, hβ]
        exact ht.symm
      have h1 : CommRingCat.ofHom (algebraMap A C.B) ≫ γ = CommRingCat.ofHom (algebraMap A C.B) ≫ β := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_comp]
        exact h0
      have h2 := congrArg CommRingCat.Hom.hom h1
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using h2
    obtain ⟨σ, hσ⟩ := exists_eq_comp C γ.hom β.hom hA
    refine ⟨σ, Over.OverMorphism.ext ?_⟩
    rw [fibAct_left, ← hβ, act, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom, hσ]

end RamanujanPetersson.EtArtinVan.Lisse

end

end


