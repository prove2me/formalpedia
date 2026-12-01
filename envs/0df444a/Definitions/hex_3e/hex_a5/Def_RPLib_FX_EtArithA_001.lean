-- Prove2me | Definitions.hex_3e.hex_a5.Def_RPLib_FX_EtArithA_001
-- name    : RPLib_FX_EtArithA_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:09:34.375724+00:00
-- url     : https://prove2.me/theorems/3ea5dc98-1085-53ef-b85e-719641279ab5
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 001
-- statement:
--   File 001 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_A_O2TB2a`: S4-EtPBC-A, L3b (TB2a): section calculus for base change
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_EtPBC_C2_HPullG`: S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)
--   * `S4.Def_RP_EtPBC_C2_ExtTrE`: S4-EtPBC-C2, part 5b: `Ext^n(Λ_P, c.ext F)` along an isomorphism of compactification data
--   * `S4.Def_RP_EtArith_A_ArAp`: S4-EtArith-A, part P5-FROB (step E5a'): `lerayPushEquiv` in `Ext` form
--   * `S4.Def_RP_EtPBC_B_ProjA`: S4-EtPBC-B, E2: the projection formula on stalks, rank one
--   * `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
--   * `S4.Def_RP_EtArith_A_Weil`: S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`
--   * `S4.Def_RP_EtArith_A_FrobNatB`: S4-EtArith-A, part 6b (row FROB-HC): naturality of `frob` on `H_c` in Weil maps
--   * `S4.Def_RP_EtArith_A_ArithH`: S4-EtArith-A, part 11c (row P15-FROB): `Hiso` as `Hmap` (generic)
--   * `S4.Def_RP_EtArith_A_ExtTrI`: S4-EtArith-A, part (A2-FROB, cube i): the closed half of `extTr` is a base change cell
--   * `S4.Def_RP_EtPBC_C4_ResBC`: S4-EtPBC-C4, part 17: `bcCell` of an etale square is `pushResBC` (F1 of the bcMor compatibility)
--   * `S4.Def_RP_EtArith_A_LshCell`
--   * `S4.Def_RP_EtArith_A_PasteH`: Horizontal pasting of base change cells and vertical pasting of extension-by-zero cells
--   * `S4.Def_RP_EtArith_A_KsGenB`: S4-EtArith-A, part KEY-SIGMA (generic B): the cube of base change morphisms
--   * `S4.Def_RP_EtLeray_NatN1`: S4-EtLeray, part 20: naturality in `N` of the dimension shift
--   * `S4.Def_RP_EtLeray_NatN2`: S4-EtLeray, part 21: naturality in `N` of `R¹ N ≅ coker(Rπ)` and of row `1`
--   * `S4.Def_RP_EtLeray_NatN3`: S4-EtLeray, part 22: `rowEquiv` and `lerayRowEquiv` are natural in `N`
--   * `S4.Def_RP_EtLeray_NatM`: S4-EtLeray, part 19: transport of `Ext` along exact functors; edge and `δ` under transport
--   * `S4.Def_RP_EtLeray_TrA`: S4-EtLeray, part 23: injective resolutions along an exact functor
--   * `S4.Def_RP_EtLeray_TrB`: S4-EtLeray, part 24: the transport isomorphisms `trIso i N : eD (R^i N) ≅ R'^i (eC N)`
--   * `S4.Def_RP_EtArith_A_TrBcA`: S4-EtArith-A, part P5a(i): the transport isomorphisms are base change morphisms (degrees 0, 1)
--   * `S4.Def_RP_EtArith_A_KsGenA`: S4-EtArith-A, part KEY-SIGMA (generic A): the closed core of `keyIso` is a base change morphism
--   * `S4.Def_RP_EtArith_A_KsGenC`: S4-EtArith-A, part KEY-SIGMA (generic C): the closed core as a definition
--   * `S4.Def_RP_EtArith_A_KsClB`: S4-EtArith-A, part KEY-SIGMA (closed B): the σ-square of `closedKeyIso` (generic in the schemes)
--   * `S4.Def_RP_EtArith_A_KsBrA`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step A): `closedKeyIso` as a `keyShape`
--   * `S4.Def_RP_EtArith_A_KsBrC`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step C): `closedKeyIso` is `closedGen`
--   * `S4.Def_RP_EtArith_A_TrJ`: The lsh half of `extTr` is the extension-by-zero base change cell
--   * `S4.Def_RP_EtArith_A_PIdA`: S4-EtArith-A, part KEY-SIGMA (face C, step C-d): `pullIdIso` on sections
--   * `S4.Def_RP_EtArith_A_CptSig`: S4-EtArith-A, part 3 (row SIGMA): `σ` on the lib's compactifications
--   * `S4.Def_RP_EtArith_A_CubeI`: S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube
--   * `S4.Def_RP_EtArith_A_OkC`: S4-EtArith-A, part KEY-SIGMA (face C): the outer cube of `openKeyIso`
--   * `S4.Def_RP_EtArith_A_OkJ`: S4-EtArith-A, part KEY-SIGMA (face C, step L): the lsh face of `openKeyIso`
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_e8.hex_cd.Def_RPLib_FX_EtLerayHcL_001
import Definitions.hex_0b.hex_a0.Def_RPLib_FX_EtPBCC2_005
import Definitions.hex_d6.hex_a5.Def_RPLib_FX_EtPBCC3_021

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 001

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_A_O2TB2a`: S4-EtPBC-A, L3b (TB2a): section calculus for base change
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_EtPBC_C2_HPullG`: S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)
* `S4.Def_RP_EtPBC_C2_ExtTrE`: S4-EtPBC-C2, part 5b: `Ext^n(Λ_P, c.ext F)` along an isomorphism of compactification data
* `S4.Def_RP_EtArith_A_ArAp`: S4-EtArith-A, part P5-FROB (step E5a'): `lerayPushEquiv` in `Ext` form
* `S4.Def_RP_EtPBC_B_ProjA`: S4-EtPBC-B, E2: the projection formula on stalks, rank one
* `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
* `S4.Def_RP_EtArith_A_Weil`: S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`
* `S4.Def_RP_EtArith_A_FrobNatB`: S4-EtArith-A, part 6b (row FROB-HC): naturality of `frob` on `H_c` in Weil maps
* `S4.Def_RP_EtArith_A_ArithH`: S4-EtArith-A, part 11c (row P15-FROB): `Hiso` as `Hmap` (generic)
* `S4.Def_RP_EtArith_A_ExtTrI`: S4-EtArith-A, part (A2-FROB, cube i): the closed half of `extTr` is a base change cell
* `S4.Def_RP_EtPBC_C4_ResBC`: S4-EtPBC-C4, part 17: `bcCell` of an etale square is `pushResBC` (F1 of the bcMor compatibility)
* `S4.Def_RP_EtArith_A_LshCell`
* `S4.Def_RP_EtArith_A_PasteH`: Horizontal pasting of base change cells and vertical pasting of extension-by-zero cells
* `S4.Def_RP_EtArith_A_KsGenB`: S4-EtArith-A, part KEY-SIGMA (generic B): the cube of base change morphisms
* `S4.Def_RP_EtLeray_NatN1`: S4-EtLeray, part 20: naturality in `N` of the dimension shift
* `S4.Def_RP_EtLeray_NatN2`: S4-EtLeray, part 21: naturality in `N` of `R¹ N ≅ coker(Rπ)` and of row `1`
* `S4.Def_RP_EtLeray_NatN3`: S4-EtLeray, part 22: `rowEquiv` and `lerayRowEquiv` are natural in `N`
* `S4.Def_RP_EtLeray_NatM`: S4-EtLeray, part 19: transport of `Ext` along exact functors; edge and `δ` under transport
* `S4.Def_RP_EtLeray_TrA`: S4-EtLeray, part 23: injective resolutions along an exact functor
* `S4.Def_RP_EtLeray_TrB`: S4-EtLeray, part 24: the transport isomorphisms `trIso i N : eD (R^i N) ≅ R'^i (eC N)`
* `S4.Def_RP_EtArith_A_TrBcA`: S4-EtArith-A, part P5a(i): the transport isomorphisms are base change morphisms (degrees 0, 1)
* `S4.Def_RP_EtArith_A_KsGenA`: S4-EtArith-A, part KEY-SIGMA (generic A): the closed core of `keyIso` is a base change morphism
* `S4.Def_RP_EtArith_A_KsGenC`: S4-EtArith-A, part KEY-SIGMA (generic C): the closed core as a definition
* `S4.Def_RP_EtArith_A_KsClB`: S4-EtArith-A, part KEY-SIGMA (closed B): the σ-square of `closedKeyIso` (generic in the schemes)
* `S4.Def_RP_EtArith_A_KsBrA`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step A): `closedKeyIso` as a `keyShape`
* `S4.Def_RP_EtArith_A_KsBrC`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step C): `closedKeyIso` is `closedGen`
* `S4.Def_RP_EtArith_A_TrJ`: The lsh half of `extTr` is the extension-by-zero base change cell
* `S4.Def_RP_EtArith_A_PIdA`: S4-EtArith-A, part KEY-SIGMA (face C, step C-d): `pullIdIso` on sections
* `S4.Def_RP_EtArith_A_CptSig`: S4-EtArith-A, part 3 (row SIGMA): `σ` on the lib's compactifications
* `S4.Def_RP_EtArith_A_CubeI`: S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube
* `S4.Def_RP_EtArith_A_OkC`: S4-EtArith-A, part KEY-SIGMA (face C): the outer cube of `openKeyIso`
* `S4.Def_RP_EtArith_A_OkJ`: S4-EtArith-A, part KEY-SIGMA (face C, step L): the lsh face of `openKeyIso`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_A_O2TB2a =====
section

/-!
# S4-EtPBC-A, L3b (TB2a): section calculus for base change

* `etPull_hom_ext`: maps into `X ×_Y T` agree if their first components agree;
* `etIdPull g : etId X ≅ X ×_Y Y`, `pullUnit g : Λ_X ≅ g^*Λ_Y`, `pullUnit_one`;
* `unit_hom_ext`: maps out of `Λ_X` are determined by the image of `1`;
* transport of pulled-back sections along `pullIsoRes`, `pullCompIso`, `pullCongr`, `(pull g).map`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.EtMV

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.GenAlg

universe u

section TB2

variable {Λ : Type u} [CommRing Λ]

theorem pullCongr_pbSec {X Y : Scheme.{u}} {g g' : X ⟶ Y} (h : g = g') {F : EtSh Λ Y} {T : Y.Etale}
    {Z : X.Etale} (a : Z ⟶ (etPull g).obj T) (x : F.obj.obj (op T)) :
    (((pullCongr Λ h).hom.app F).hom.app (op Z)).hom ((((pull g Λ).obj F).obj.map a.op).hom (pbSec g x)) =
      ((((pull g' Λ).obj F).obj.map (a ≫ etPullCongr h T).op).hom (pbSec g' x)) := by
  subst h
  rw [etPullCongr_rfl, Category.comp_id]
  rfl

theorem pullCompIso_hom_pbSec {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y) {F : EtSh Λ Y} {V : Y.Etale}
    {Z : W.Etale} (a : Z ⟶ (etPull (g ≫ f)).obj V) (x : F.obj.obj (op V)) :
    (((pullCompIso Λ g f).hom.app F).hom.app (op Z)).hom
        ((((pull (g ≫ f) Λ).obj F).obj.map a.op).hom (pbSec (g ≫ f) x)) =
      ((((pull g Λ).obj ((pull f Λ).obj F)).obj.map (a ≫ (etPullCompIso g f).hom.app V).op).hom
        (pbSec g (pbSec f x))) := by
  rw [map_comp_apply_sh, ← pbSec_comp]
  exact congrArg (fun ψ => ψ.hom (pbSec (g ≫ f) x)) (((pullCompIso Λ g f).hom.app F).hom.naturality a.op)

end TB2

section TB2o

/-! Op-form section calculus: restriction maps are op-morphisms `a : op T ⟶ op Z` that are passed through
unchanged, so consecutive steps meet in syntactically equal terms (this keeps kernel checks cheap). -/

end TB2o

end RamanujanPetersson.EtPBC.EtMV

end

end

-- ===== S4.Def_RP_EtCompact_SpOne =====
section

/-!
# S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`

* `toId`, `restr_eq`, `restr1`-`restr3`: restrictions of a global section `z` only depend on the source object;
* section formulas `unit_sec`, `counit_sec`, `pushResBC_sec` (all `rfl`);
* `chainIso_gg`, `trIso_gg`, `genIso_gg`: the generic-stalk transport on global germs;
* **`spHom'_gg`**: `κ_F (gg s F z) = gg (j η) F z` for `κ_F = unit_s ≫ spHom' ≫ resTrIso j η` and global `z`;
* `oneStalk_gg`, **`spOne`**: `κ` sends `1_s̄` to `1_{j η̄}` for the constant sheaf `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpOne

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GGerm

section Restr

end Restr

section Sec

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

theorem unit_sec (F : EtSh Λ X) (W : X.Etale) (x : F.obj.obj (op W)) :
    (((resAdj g Λ).unit.app F).hom.app (op W)).hom x = (F.obj.map ((etCompAdj g).counit.app W).op).hom x := rfl

theorem counit_sec (H : EtSh Λ U) (W : U.Etale) (x : ((res g Λ).obj ((push g Λ).obj H)).obj.obj (op W)) :
    (((resAdj g Λ).counit.app H).hom.app (op W)).hom x = (H.obj.map ((etCompAdj g).unit.app W).op).hom x := rfl

variable {V : Scheme.{u}} (c : V ⟶ X) [Etale c] (j : U ⟶ X)

theorem pushResBC_sec (G : EtSh Λ U) (W : V.Etale) (x : ((res c Λ).obj ((push j Λ).obj G)).obj.obj (op W)) :
    (((pushResBC c j Λ).hom.app G).hom.app (op W)).hom x =
      (G.obj.map (𝟙 ((etComp (pullback.snd c j)).obj ((etPull (pullback.fst c j)).obj W))).op).hom
        ((G.obj.map ((etBC c j).inv.app W).op).hom x) := rfl

end Sec

section Chain

end Chain

section Gen

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.SpOne

end

end

-- ===== S4.Def_RP_EtPBC_C2_HPullG =====
section

/-! # S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)

For an exact functor `L : C ⥤ C'` of abelian categories and `u : A' ⟶ L A`:
* `extPullHom L u n : Ext^n(A, M) →+ Ext^n(A', L M)`, `x ↦ u^* L(x)` (from `Functor.mapExtAddHom`, `Ext.precomp`);
  `extPullHom_apply`, `extPullHom_bijective` (for `u` an isomorphism and `L` bijective on `Ext`),
  `extPullHom_natural` (in `M`);
* `extPullEquiv L u n hL : Ext^n(A, M) ≃+ Ext^n(A', L M)`, `extPullEquiv_apply`, `extPullEquiv_natural`;
* `hExtOf T h`: the `HasExt` instance of a type `T = Ext X Y n`.
All `HasExt` instances are implicit binders, so a concrete instantiation carries exactly the instance terms of
its concrete statement (kernel cost: `scratch/kb/kernel_tax_raw_hasext.md`).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

universe u

section Gen
variable {C C' : Type*} [Category C] [Category C'] [Abelian C] [Abelian C']
  (L : C ⥤ C') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

theorem extPullHom_natural {hC : HasExt.{u} C} {hC' : HasExt.{u} C'} {A M M' : C} {A' : C'}
    (u : A' ⟶ L.obj A) (φ : M ⟶ M') (n : ℕ) (x : Ext.{u} A M n) :
    extPullHom (hC := hC) (hC' := hC') L u n (x.comp (Ext.mk₀ φ) (add_zero n)) =
      (extPullHom (hC := hC) (hC' := hC') L u n x).comp (Ext.mk₀ (L.map φ)) (add_zero n) := by
  rw [extPullHom_apply, extPullHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

/-- Naturality of `extPullEquiv` in `M` (generic). -/
theorem extPullEquiv_natural {hC : HasExt.{u} C} {hC' : HasExt.{u} C'} {hC₂ : HasExt.{u} C}
    {hC₂' : HasExt.{u} C'} {hC₃ : HasExt.{u} C} {hC₄ : HasExt.{u} C} {hC₄' : HasExt.{u} C'}
    {hC₅ : HasExt.{u} C} {A M M' : C} {A' : C'} (u : A' ⟶ L.obj A) [IsIso u] (φ : M ⟶ M') (n : ℕ)
    (hL : Function.Bijective (fun x : @Ext.{u} C _ _ hC₃ A M n =>
      @Ext.mapExactFunctor C _ _ C' _ _ L _ _ _ hC₂ hC₂' A M n x))
    (hL' : Function.Bijective (fun x : @Ext.{u} C _ _ hC₅ A M' n =>
      @Ext.mapExactFunctor C _ _ C' _ _ L _ _ _ hC₄ hC₄' A M' n x)) (x : Ext.{u} A M n) :
    extPullEquiv (hC := hC) (hC' := hC') L u n hL' (x.comp (Ext.mk₀ φ) (add_zero n)) =
      (extPullEquiv (hC := hC) (hC' := hC') L u n hL x).comp (Ext.mk₀ (L.map φ)) (add_zero n) :=
  extPullHom_natural L u φ n x

end Gen

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C2_ExtTrE =====
section

/-! # S4-EtPBC-C2, part 5b: `Ext^n(Λ_P, c.ext F)` along an isomorphism of compactification data

For `d : CptIso c₂ c₁` (C1):
* `extTrApp d Λ F : eP^*(c₁.ext F) ≅ c₂.ext (eX^* F)` (C1's `extTr` at `F`), natural in `F` (`extTrApp_natural`);
* `extHTrE d Λ F n : Ext^n(Λ_{P₁}, c₁.ext F) ≃+ Ext^n(Λ_{P₂}, c₂.ext (eX^* F))` (pull-back along `eP`, then
  `extTrApp`; all `HasExt` instances `GalTrE.hasExtEt`), **natural in the sheaf** (`extHTrE_natural`).
Generic: `extIsoRight_comp`, `extPullEquiv_trans_natural`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

section GenE

end GenE

section Tr
variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁) (Λ : Type u) [CommRing Λ]

theorem extTrApp_natural {F F' : EtSh Λ X₁} (φ : F ⟶ F') :
    (pull d.eP.hom Λ).map ((c₁.ext Λ).map φ) ≫ (extTrApp d Λ F').hom =
      (extTrApp d Λ F).hom ≫ (c₂.ext Λ).map ((pull d.eX.hom Λ).map φ) :=
  (extTr d Λ).hom.naturality φ

end Tr

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtArith_A_ArAp =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5a'): `lerayPushEquiv` in `Ext` form

* `lerayPushEquiv_applyA`: `lerayPushEquiv` unfolded to `lerayRowEquiv ≪≫ extIsoLeft` (by `rfl`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section Ap

theorem lerayPushEquiv_applyA {X Y : Scheme.{u}} (h : X ⟶ Y) (N : EtSh Λ X) (i : ℕ)
    (hN : ∀ q : ℕ, q ≠ i → IsZero (((push h Λ).rightDerived q).obj N)) (m : ℕ)
    (x : Ext.{u} (unitSh Λ Y) (((push h Λ).rightDerived i).obj N) m) :
    haveI : PreservesLimitsOfSize (push h Λ) := (pullAdj h Λ).rightAdjoint_preservesLimits
    haveI : PreservesFiniteLimits (push h Λ) := inferInstance
    lerayPushEquiv h N i hN m x =
      ((lerayRowEquiv (pullAdj h Λ) (unitSh Λ Y) i N hN m).trans (extIsoLeft (EtMV.pullUnit Λ h) N (m + i))) x :=
  rfl

end Ap

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtPBC_B_ProjA =====
section

/-!
# S4-EtPBC-B, E2: the projection formula on stalks, rank one

For `c : Cpt f` with `PBCGood` for `c.fbar` at `s` and `K` on `B` with `s^* K ≅ Λ` (a lisse sheaf of rank one
at a geometric point): **`proj_stalk_one`**: `(R^q f_!(F ⊗ f^* K))_s ≃+ (R^q f_! F)_s`.
Through `rshriek_stalk`: on the geometric fibre `ι_X^*(F ⊗ f^* K) ≅ ι_X^* F ⊗ f_s^* s^* K ≅ ι_X^* F`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

section Proj

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B) (Λ : Type u) [CommRing Λ]

/-- `c'.Hc` of isomorphic sheaves (`S = univ`). -/
def hcIso {Y B' : Scheme.{u}} {f' : Y ⟶ B'} (c' : Cpt f') {G G' : EtSh Λ Y} (e : G ≅ G') (q : ℕ) :
    c'.Hc Λ Set.univ G q ≃+ c'.Hc Λ Set.univ G' q :=
  Hiso Λ ((c'.ext Λ).mapIso (cutUnivIso (Λ := Λ) G ≪≫ e ≪≫ (cutUnivIso (Λ := Λ) G').symm)) q

end Proj

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtArith_A_FrobNat =====
section

/-!
# S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`

* `hcMapU c a n : H^n_c(X, F) →+ H^n_c(X, G)` for a sheaf map `a : F ⟶ G` (`S = univ`);
* `hcIso_natural`: `hcIso` (S4-EtPBC-B) commutes with `hcMapU`.
(Part 6b, `Def_RP_EtArith_A_FrobNatB`: `hcTr_natural`, `arithHc_natural`, `frobHc_natural`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section ExtAlg

variable {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]

theorem ext_comp_mk₀_comp_mk₀ {A B B' B'' : C} {n : ℕ} (x : Ext.{u} A B n) (f : B ⟶ B') (g : B' ⟶ B'') :
    (x.comp (Ext.mk₀ f) (add_zero n)).comp (Ext.mk₀ g) (add_zero n) = x.comp (Ext.mk₀ (f ≫ g)) (add_zero n) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

end ExtAlg

section Map

end Map

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_Weil =====
section

/-!
# S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`

For a scheme `X` with an automorphism `σ : X ≅ X` (an `F_q`-structure: `σ` covers `Spec (Frob_K)`):
* **`WeilSh Λ σ`**: an étale sheaf `G` with `φ : σ^* G ≅ G`; `WeilHom` (maps commuting with `φ`);
* operations: `pullW f hf` (pullback along `f` with `f ≫ σ_Y = σ_X ≫ f`, twisting iso `pullSq f hf`),
  `constW M` / `unitW`
  (canonical `φ` on constant sheaves), `tensW` (`⊗`), `rshriekW d q` (`R^q f_!` along a
  `d : CptIso c c`, with `φ` from S4-EtPBC-C1's `cptTr`);
* **`arithHc d W n`**: `H^n_c(X, G) ≃+ H^n_c(X, G)` (C2 `hcTr d` then `hcIso c φ`) and the geometric Frobenius
  **`frobHc d W n := (arithHc d W n).symm`** (convention of Def_RP_Kummer_Frob / review R4: `F = φ⁻¹`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2

universe u

variable (Λ : Type u) [CommRing Λ]

/-- **A Weil sheaf** on `(X, σ)`: an étale sheaf `G` with `φ : σ^* G ≅ G`. -/
structure WeilSh {X : Scheme.{u}} (σ : X ≅ X) where
  /-- the underlying sheaf -/
  G : EtSh Λ X
  /-- the Frobenius structure `σ^* G ≅ G` -/
  φ : (pull σ.hom Λ).obj G ≅ G

variable {Λ}

section Pull

end Pull

section Const

end Const

section Rshriek

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- **`R^q f_!` of a Weil sheaf** along `d : CptIso c c` (the Frobenius structure of the
compactification): `σ_B^* R^q f_! G ≅ R^q f_! σ_X^* G ≅ R^q f_! G` (S4-EtPBC-C1 `cptTr`). -/
def rshriekW (q : ℕ) (W : WeilSh Λ d.eX) : WeilSh Λ d.eB where
  G := (c.Rshriek Λ q).obj W.G
  φ := (cptTr d Λ q).app W.G ≪≫ (c.Rshriek Λ q).mapIso W.φ

theorem rshriekW_G (q : ℕ) (W : WeilSh Λ d.eX) : (rshriekW d q W).G = (c.Rshriek Λ q).obj W.G := rfl

theorem rshriekW_φ (q : ℕ) (W : WeilSh Λ d.eX) :
    (rshriekW d q W).φ = (cptTr d Λ q).app W.G ≪≫ (c.Rshriek Λ q).mapIso W.φ := rfl

/-- **The arithmetic Frobenius on `H^n_c(X, G)`** of a Weil sheaf on `(X, d.eX)`:
`H^n_c(X, G) ≃+ H^n_c(X, σ^* G) ≃+ H^n_c(X, G)` (S4-EtPBC-C2 `hcTr d`, then `φ`). -/
def arithHc (W : WeilSh Λ d.eX) (n : ℕ) : c.Hc Λ Set.univ W.G n ≃+ c.Hc Λ Set.univ W.G n :=
  (hcTr d Λ W.G n).trans (hcIso Λ c W.φ n)

end Rshriek

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_FrobNatB =====
section

/-!
# S4-EtArith-A, part 6b (row FROB-HC): naturality of `frob` on `H_c` in Weil maps

* `cutTrIso_natural`, **`hcTr_natural`** (S4-EtPBC-C2's `hcTr d` is natural in the sheaf, for a self-`CptIso`
  `d : CptIso c c`, the Frobenius setting);
* **`arithHc_natural`, `frobHc_natural`**: for a Weil map `a : W ⟶ W'` on `(X, d.eX)`,
  `frob ∘ a_* = a_* ∘ frob` on `H^n_c(X, -)`.

Kernel cost note: every declaration whose statement mentions `H^n_c` pays about 2.5 s of kernel time per scheme
(the raw `HasExt` proof `H._proof_8`); `hcTr_natural` is therefore stated for `d : CptIso c c` (one scheme), and
`arithHc_natural` is a term-mode instance of the generic `comm2`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2

universe u

section GenSq

end GenSq

variable {Λ : Type u} [CommRing Λ]

section Tr

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- `cutTrIso` at the level of isos (propositional unfolding: no kernel evaluation of `.hom`). -/
theorem cutTrIso_eq (G : EtSh Λ X₁) : cutTrIso d Λ G = (extTr d Λ).app (cut Λ Set.univ G) ≪≫
    (c₂.ext Λ).mapIso ((pull d.eX.hom Λ).mapIso (cutUnivIso G) ≪≫ (cutUnivIso _).symm) := rfl

end Tr

section Frob

end Frob

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArithH =====
section

/-!
# S4-EtArith-A, part 11c (row P15-FROB): `Hiso` as `Hmap` (generic)

* `Hiso_eq_Hmap`: `Hiso e = Hmap e.hom`; `Hiso_Hmap`: `Hiso` along isos commuting with a square of maps.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section Gen

/-- `Hiso` is `Hmap` of the forward map. -/
theorem Hiso_eq_Hmap {Y : Scheme.{u}} {F G : EtSh Λ Y} (e : F ≅ G) (n : ℕ) (x : H Λ F n) :
    Hiso Λ e n x = Hmap Λ e.hom n x := by
  simp only [Hiso, extIsoRight_apply, Hmap_apply]

end Gen

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ExtTrI =====
section

/-!
# S4-EtArith-A, part (A2-FROB, cube i): the closed half of `extTr` is a base change cell

For an isomorphism of schemes `e : W ≅ W'`:
* site maps `unSite e U : U ⟶ e⁻¹(e U)` and `coSite e V : e(e⁻¹ V) ⟶ V` (nested `etPull`);
* sections: `pushHomInv_hom_sec`, **`pullIsoPushInv_inv_sec`** and **`pullIsoPushInv_hom_pbSec`**
  (`e^* ≅ (e⁻¹)_*` on pulled-back sections).

For `d : CptIso c₂ c₁`:
* `trI d : i₁_* ⋙ eP^* ≅ eZ^* ⋙ i₂_*` (the closed-immersion half of S4-EtPBC-C1's `extTr d`);
* **`trI_hom_app`**: `trI d` is the base change cell `bcCell (eZ, eP, i₁, i₂)` of the square `d.hi`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

section Site

theorem etPull2_ext {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) {Z : A.Etale} {T : C.Etale}
    {m₁ m₂ : Z ⟶ (etPull a).obj ((etPull b).obj T)}
    (H : m₁.left ≫ pullback.fst _ a ≫ pullback.fst T.hom b = m₂.left ≫ pullback.fst _ a ≫ pullback.fst T.hom b) :
    m₁ = m₂ := by
  have k2 : ∀ m : Z ⟶ (etPull a).obj ((etPull b).obj T),
      m.left ≫ pullback.fst _ a ≫ pullback.snd T.hom b = Z.hom ≫ a := fun m =>
    (whisker_eq _ pullback.condition).trans (MorphismProperty.Over.w_assoc m _)
  refine etPull_hom_ext a (pullback.hom_ext ?_ ?_)
  · simpa only [Category.assoc] using H
  · simp only [Category.assoc]
    exact (k2 m₁).trans (k2 m₂).symm

theorem etPull1_ext_r {X Y : Scheme.{u}} (g : X ⟶ Y) {Z : X.Etale} {T : Y.Etale} {a b : Z ⟶ (etPull g).obj T}
    (h : a.left ≫ pullback.fst T.hom g ≫ 𝟙 T.left = b.left ≫ pullback.fst T.hom g ≫ 𝟙 T.left) : a = b := by
  have h2 := h
  rw [show pullback.fst T.hom g ≫ 𝟙 T.left = pullback.fst T.hom g from Category.comp_id _] at h2
  exact etPull_hom_ext g h2

theorem etPull2_ext_r {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) {Z : A.Etale} {T : C.Etale}
    {m₁ m₂ : Z ⟶ (etPull a).obj ((etPull b).obj T)}
    (H : m₁.left ≫ pullback.fst _ a ≫ pullback.fst T.hom b ≫ 𝟙 T.left =
      m₂.left ≫ pullback.fst _ a ≫ pullback.fst T.hom b ≫ 𝟙 T.left) : m₁ = m₂ := by
  have H2 := H
  rw [show pullback.fst T.hom b ≫ 𝟙 T.left = pullback.fst T.hom b from Category.comp_id _] at H2
  exact etPull2_ext a b H2

theorem map_left_fst_r {X Y : Scheme.{u}} (f : X ⟶ Y) {V' V : Y.Etale} (m : V' ⟶ V) {T : Scheme.{u}}
    (k : V.left ⟶ T) :
    ((etPull f).map m).left ≫ pullback.fst V.hom f ≫ k = pullback.fst V'.hom f ≫ m.left ≫ k := by
  rw [← Category.assoc, etPull_map_left_fst (f := f) m, Category.assoc]

theorem etPullIdC_hom_left {X : Scheme.{u}} (V : X.Etale) :
    (etPullIdC V).hom.left = pullback.fst V.hom (𝟙 X) := rfl

theorem etPullIdC_inv_fst_r {X : Scheme.{u}} (V : X.Etale) {W : Scheme.{u}} (k : V.left ⟶ W) :
    (etPullIdC V).inv.left ≫ pullback.fst V.hom (𝟙 X) ≫ k = k := by
  change pullback.lift (𝟙 V.left) V.hom (by simp) ≫ pullback.fst V.hom (𝟙 X) ≫ k = k
  rw [pullback.lift_fst_assoc, Category.id_comp]

variable {W W' : Scheme.{u}} (e : W ≅ W')

/-- The canonical site map `U ⟶ e⁻¹(e U)` (`U ≅ (𝟙)⁻¹ U = (e ≫ e⁻¹)⁻¹ U ≅ e⁻¹ (e⁻¹)⁻¹ U`). -/
def unSite (U : W.Etale) : U ⟶ (etPull e.hom).obj ((etPull e.inv).obj U) :=
  (etPullIdC U).inv ≫ etPullCongr e.hom_inv_id.symm U ≫ (etPullCompIso e.hom e.inv).hom.app U

/-- The canonical site map `(e⁻¹)⁻¹ (e⁻¹ V) ⟶ V`. -/
def coSite (V : W'.Etale) : (etPull e.inv).obj ((etPull e.hom).obj V) ⟶ V :=
  (etPullCompIso e.inv e.hom).inv.app V ≫ etPullCongr e.inv_hom_id V ≫ (etPullIdC V).hom

theorem unSite_fst_fst_r (U : W.Etale) {T : Scheme.{u}} (k : U.left ⟶ T) :
    (unSite e U).left ≫ pullback.fst ((etPull e.inv).obj U).hom e.hom ≫ pullback.fst U.hom e.inv ≫ k = k := by
  simp only [unSite, etLeft_comp, Category.assoc, etPullCompIso_hom_fst_fst_r, etPullCongr_left_fst_r,
    etPullIdC_inv_fst_r]

theorem coSite_left_r (V : W'.Etale) {T : Scheme.{u}} (k : V.left ⟶ T) :
    (coSite e V).left ≫ k = pullback.fst ((etPull e.hom).obj V).hom e.inv ≫ pullback.fst V.hom e.hom ≫ k := by
  simp only [coSite, etLeft_comp, Category.assoc, etPullIdC_hom_left, etPullCongr_left_fst_r,
    etPullCompIso_inv_fst_r]

theorem etLeft_id {A : Scheme.{u}} (P : A.Etale) : (𝟙 P : P ⟶ P).left = 𝟙 P.left := rfl

theorem unSite_coSite (V : W'.Etale) :
    unSite e ((etPull e.hom).obj V) ≫ (etPull e.hom).map (coSite e V) = 𝟙 _ := by
  refine etPull1_ext_r e.hom ?_
  simp only [etLeft_comp, Category.assoc, map_left_fst_r, coSite_left_r, unSite_fst_fst_r,
    etLeft_id, Category.id_comp]

end Site

variable {Λ : Type u} [CommRing Λ]

section Sec

theorem pushCongr_hom_sec {A B : Scheme.{u}} {f f' : A ⟶ B} (h : f = f') (Q : EtSh Λ A) (U : B.Etale)
    (s : Q.obj.obj (op ((etPull f).obj U))) :
    (((RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) h).hom.app Q).hom.app (op U)).hom s =
      (Q.obj.map (etPullCongr h.symm U).op).hom s := by
  subst h
  simp [RamanujanPetersson.EtLeray.pushCongr, etPullCongr_rfl]

theorem pushCompIso_hom_sec {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (Q : EtSh Λ A) (U : C.Etale)
    (s : ((push g Λ).obj Q).obj.obj (op ((etPull f).obj U))) :
    (((pushCompIso Λ g f).hom.app Q).hom.app (op U)).hom s =
      (Q.obj.map (X := op ((etPull g).obj ((etPull f).obj U))) (Y := op ((etPull (g ≫ f)).obj U))
        ((etPullCompIso g f).hom.app U).op).hom s := rfl

theorem pushCompIso_inv_sec {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (Q : EtSh Λ A) (U : C.Etale)
    (s : Q.obj.obj (op ((etPull (g ≫ f)).obj U))) :
    (((pushCompIso Λ g f).inv.app Q).hom.app (op U)).hom s =
      (Q.obj.map (X := op ((etPull (g ≫ f)).obj U)) (Y := op ((etPull g).obj ((etPull f).obj U)))
        ((etPullCompIso g f).inv.app U).op).hom s := rfl

theorem pushId_hom_sec (X : Scheme.{u}) (Q : EtSh Λ X) (U : X.Etale) (s : Q.obj.obj (op ((etPull (𝟙 X)).obj U))) :
    (((pushId Λ X).hom.app Q).hom.app (op U)).hom s = (Q.obj.map (etPullIdC U).inv.op).hom s := rfl

theorem push_map_sec {A B : Scheme.{u}} (f : A ⟶ B) {Q Q' : EtSh Λ A} (φ : Q ⟶ Q') (U : B.Etale)
    (s : Q.obj.obj (op ((etPull f).obj U))) :
    (((push f Λ).map φ).hom.app (op U)).hom s = (φ.hom.app (op ((etPull f).obj U))).hom s := rfl

theorem push_obj_map_sec {A B : Scheme.{u}} (f : A ⟶ B) (Q : EtSh Λ A) {U U' : B.Etale} (r : U' ⟶ U)
    (s : Q.obj.obj (op ((etPull f).obj U))) :
    (((push f Λ).obj Q).obj.map r.op).hom s = (Q.obj.map ((etPull f).map r).op).hom s := rfl

variable {W W' : Scheme.{u}} (e : W ≅ W')

theorem pushHomInv_hom_sec (Q : EtSh Λ W) (U : W.Etale)
    (s : Q.obj.obj (op ((etPull e.hom).obj ((etPull e.inv).obj U)))) :
    (((pushHomInv Λ e).hom.app Q).hom.app (op U)).hom s = (Q.obj.map (unSite e U).op).hom s := by
  have h0 : (pushHomInv Λ e).hom.app Q = (pushCompIso Λ e.hom e.inv).hom.app Q ≫
      (RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) e.hom_inv_id).hom.app Q ≫ (pushId Λ W).hom.app Q := rfl
  rw [h0, sh_comp_apply, sh_comp_apply, pushCompIso_hom_sec, pushCongr_hom_sec, pushId_hom_sec]
  simp only [unSite, op_comp, mapO_comp_apply]

theorem pullIsoPushInv_inv_eq :
    (pullIsoPushInv Λ e).inv = (Functor.leftUnitor _).inv ≫ Functor.whiskerRight (pullPushNat Λ e).inv (push e.inv Λ) ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (pull e.hom Λ) (pushHomInv Λ e).hom ≫
      (Functor.rightUnitor _).hom := by
  simp only [pullIsoPushInv, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Category.assoc]

theorem pullPushNat_inv : (pullPushNat Λ e).inv = (pullAdj e.hom Λ).unit := rfl

/-- `e^* ≅ (e⁻¹)_*` (inverse) at an object (a kernel-cheap form; the `rfl` proof times out in the kernel). -/
theorem pullIsoPushInv_inv_app (F : EtSh Λ W') : (pullIsoPushInv Λ e).inv.app F =
    (push e.inv Λ).map ((pullAdj e.hom Λ).unit.app F) ≫ (pushHomInv Λ e).hom.app ((pull e.hom Λ).obj F) := by
  rw [pullIsoPushInv_inv_eq, pullPushNat_inv]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.leftUnitor_inv_app,
    Functor.rightUnitor_hom_app, Functor.associator_hom_app, Category.id_comp]
  exact congrArg _ (Category.comp_id _)

/-- Generic form of `pullIsoPushInv_inv_sec` (functor `L`, the `pushHomInv` component `B` and the section `s`
abstract, so the kernel never evaluates the `eqToHom` inside `pushHomInv`). -/
theorem pushInvSec_gen {L : EtSh Λ W' ⥤ EtSh Λ W} (η : 𝟭 _ ⟶ L ⋙ push e.hom Λ) (F : EtSh Λ W')
    (B : (push e.hom Λ ⋙ push e.inv Λ).obj (L.obj F) ⟶ (𝟭 (EtSh Λ W)).obj (L.obj F))
    (hB : ∀ (U : W.Etale) (s : (L.obj F).obj.obj (op ((etPull e.hom).obj ((etPull e.inv).obj U)))),
      (B.hom.app (op U)).hom s = ((L.obj F).obj.map (unSite e U).op).hom s)
    (φ : (push e.inv Λ).obj F ⟶ L.obj F)
    (hφ : φ = (push e.inv Λ).map (η.app F) ≫ B) (U : W.Etale)
    (z : F.obj.obj (op ((etPull e.inv).obj U))) (s : (L.obj F).obj.obj (op ((etPull e.hom).obj ((etPull e.inv).obj U))))
    (hs : ((η.app F).hom.app (op ((etPull e.inv).obj U))).hom z = s) :
    (φ.hom.app (op U)).hom z = ((L.obj F).obj.map (unSite e U).op).hom s := by
  subst hφ hs
  rw [sh_comp_apply]
  exact (congrArg _ (push_map_sec e.inv (η.app F) U z)).trans (hB U _)

/-- **`e^* ≅ (e⁻¹)_*` (inverse) on sections**: `z ↦ (unSite)^*(e^* z)`. -/
theorem pullIsoPushInv_inv_sec (F : EtSh Λ W') (U : W.Etale) (z : F.obj.obj (op ((etPull e.inv).obj U))) :
    (((pullIsoPushInv Λ e).inv.app F).hom.app (op U)).hom z =
      (((pull e.hom Λ).obj F).obj.map (unSite e U).op).hom (pbSec e.hom z) :=
  pushInvSec_gen e (pullAdj e.hom Λ).unit F ((pushHomInv Λ e).hom.app ((pull e.hom Λ).obj F))
    (pushHomInv_hom_sec e ((pull e.hom Λ).obj F)) _ (pullIsoPushInv_inv_app e F) U z (pbSec e.hom z)
    (unit_pbSec e.hom F _ z)

/-- **`e^* ≅ (e⁻¹)_*` on pulled-back sections**: `e^* x ↦ (coSite)^* x`. -/
theorem pullIsoPushInv_hom_pbSec (F : EtSh Λ W') (V : W'.Etale) (x : F.obj.obj (op V)) :
    (((pullIsoPushInv Λ e).hom.app F).hom.app (op ((etPull e.hom).obj V))).hom (pbSec e.hom x) =
      (F.obj.map (coSite e V).op).hom x := by
  have h : pbSec e.hom x = (((pullIsoPushInv Λ e).inv.app F).hom.app (op ((etPull e.hom).obj V))).hom
      ((F.obj.map (coSite e V).op).hom x) := by
    rw [pullIsoPushInv_inv_sec, pbSec_restrict, ← mapO_comp_apply, ← op_comp, unSite_coSite, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [h, ← sh_comp_apply, Iso.inv_hom_id_app]
  rfl

theorem sh_comp_apply_of {Y : Scheme.{u}} {F G K : EtSh Λ Y} (φ : F ⟶ G) (ψ : G ⟶ K) (V : Y.Etaleᵒᵖ)
    (s : F.obj.obj V) (t : G.obj.obj V) (h : (φ.hom.app V).hom s = t) :
    ((φ ≫ ψ).hom.app V).hom s = (ψ.hom.app V).hom t := by
  rw [sh_comp_apply, h]

end Sec

section TrI

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

variable (Λ) in
/-- **The closed half of `extTr d`**: `i₁_* ⋙ eP^* ≅ i₁_* ⋙ (eP⁻¹)_* ≅ (eZ⁻¹)_* ⋙ i₂_* ≅ eZ^* ⋙ i₂_*`. -/
def trI : push c₁.i Λ ⋙ pull d.eP.hom Λ ≅ pull d.eZ.hom Λ ⋙ push c₂.i Λ :=
  Functor.isoWhiskerLeft (push c₁.i Λ) (pullIsoPushInv Λ d.eP) ≪≫ pushCompIso Λ c₁.i d.eP.inv ≪≫
    RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) d.hi' ≪≫ (pushCompIso Λ d.eZ.inv c₂.i).symm ≪≫
    Functor.isoWhiskerRight (pullIsoPushInv Λ d.eZ).symm (push c₂.i Λ)

theorem trI_hom_app_eq (H : EtSh Λ c₁.Z) :
    (trI Λ d).hom.app H = (pullIsoPushInv Λ d.eP).hom.app ((push c₁.i Λ).obj H) ≫
      (pushCompIso Λ c₁.i d.eP.inv).hom.app H ≫
      (RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) d.hi').hom.app H ≫
      (pushCompIso Λ d.eZ.inv c₂.i).inv.app H ≫ (push c₂.i Λ).map ((pullIsoPushInv Λ d.eZ).inv.app H) :=
  rfl

/-- The site identity behind `trI_hom_app`. -/
theorem trI_site (V : c₁.P.Etale) :
    unSite d.eZ ((etPull c₂.i).obj ((etPull d.eP.hom).obj V)) ≫ (etPull d.eZ.hom).map
      ((etPullCompIso d.eZ.inv c₂.i).inv.app ((etPull d.eP.hom).obj V) ≫
        etPullCongr d.hi'.symm ((etPull d.eP.hom).obj V) ≫
        (etPullCompIso c₁.i d.eP.inv).hom.app ((etPull d.eP.hom).obj V) ≫
        (etPull c₁.i).map (coSite d.eP V)) =
      bcSite d.eZ.hom d.eP.hom c₁.i c₂.i d.hi V := by
  refine etPull2_ext_r d.eZ.hom c₁.i ?_
  rw [bcSite_fst_r d.eZ.hom d.eP.hom c₁.i c₂.i d.hi V (𝟙 _)]
  simp only [etLeft_comp, Category.assoc, map_left_fst_r, coSite_left_r,
    etPullCompIso_hom_fst_fst_r, etPullCongr_left_fst_r, etPullCompIso_inv_fst_r, unSite_fst_fst_r]

/-- Generic form of the section computation behind `trI_hom_app` (all five
component morphisms abstract, each with its section formula: the kernel never evaluates `pushCongr`; the sections
are `pbSec` itself, never a lambda, so instances match syntactically). -/
theorem trI_sec_gen (H : EtSh Λ c₁.Z)
    (A : (pull d.eP.hom Λ).obj ((push c₁.i Λ).obj H) ⟶ (push d.eP.inv Λ).obj ((push c₁.i Λ).obj H))
    (hA : ∀ (V : c₁.P.Etale) (x : ((push c₁.i Λ).obj H).obj.obj (op V)),
      (A.hom.app (op ((etPull d.eP.hom).obj V))).hom (pbSec d.eP.hom x) =
        (((push c₁.i Λ).obj H).obj.map (coSite d.eP V).op).hom x)
    (P1 : (push c₁.i Λ ⋙ push d.eP.inv Λ).obj H ⟶ (push (c₁.i ≫ d.eP.inv) Λ).obj H)
    (hP1 : ∀ (U : c₂.P.Etale) (s : ((push c₁.i Λ).obj H).obj.obj (op ((etPull d.eP.inv).obj U))),
      (P1.hom.app (op U)).hom s =
        (H.obj.map (X := op ((etPull c₁.i).obj ((etPull d.eP.inv).obj U))) (Y := op ((etPull (c₁.i ≫ d.eP.inv)).obj U))
          ((etPullCompIso c₁.i d.eP.inv).hom.app U).op).hom s)
    (C : (push (c₁.i ≫ d.eP.inv) Λ).obj H ⟶ (push (d.eZ.inv ≫ c₂.i) Λ).obj H)
    (hC : ∀ (U : c₂.P.Etale) (s : H.obj.obj (op ((etPull (c₁.i ≫ d.eP.inv)).obj U))),
      (C.hom.app (op U)).hom s = (H.obj.map (etPullCongr d.hi'.symm U).op).hom s)
    (P2 : (push (d.eZ.inv ≫ c₂.i) Λ).obj H ⟶ (push d.eZ.inv Λ ⋙ push c₂.i Λ).obj H)
    (hP2 : ∀ (U : c₂.P.Etale) (s : H.obj.obj (op ((etPull (d.eZ.inv ≫ c₂.i)).obj U))),
      (P2.hom.app (op U)).hom s =
        (H.obj.map (X := op ((etPull (d.eZ.inv ≫ c₂.i)).obj U)) (Y := op ((etPull d.eZ.inv).obj ((etPull c₂.i).obj U)))
          ((etPullCompIso d.eZ.inv c₂.i).inv.app U).op).hom s)
    (E : (push d.eZ.inv Λ).obj H ⟶ (pull d.eZ.hom Λ).obj H)
    (hE : ∀ (U : c₂.Z.Etale) (z : H.obj.obj (op ((etPull d.eZ.inv).obj U))),
      (E.hom.app (op U)).hom z = (((pull d.eZ.hom Λ).obj H).obj.map (unSite d.eZ U).op).hom (pbSec d.eZ.hom z))
    (V : c₁.P.Etale) (y : ((push c₁.i Λ).obj H).obj.obj (op V)) :
    ((A ≫ P1 ≫ C ≫ P2 ≫ (push c₂.i Λ).map E).hom.app (op ((etPull d.eP.hom).obj V))).hom (pbSec d.eP.hom y) =
      ((((pull d.eZ.hom Λ).obj H).obj.map (bcSite d.eZ.hom d.eP.hom c₁.i c₂.i d.hi V).op).hom
        (pbSec d.eZ.hom (V := (etPull c₁.i).obj V) y)) := by
  calc _ = (E.hom.app (op ((etPull c₂.i).obj ((etPull d.eP.hom).obj V)))).hom
        ((H.obj.map ((etPullCompIso d.eZ.inv c₂.i).inv.app ((etPull d.eP.hom).obj V) ≫
          etPullCongr d.hi'.symm ((etPull d.eP.hom).obj V) ≫
          (etPullCompIso c₁.i d.eP.inv).hom.app ((etPull d.eP.hom).obj V) ≫
          (etPull c₁.i).map (coSite d.eP V)).op).hom y) := by
          refine (sh_comp_apply_of A _ _ _ _ (hA V y)).trans ?_
          refine (sh_comp_apply_of P1 _ _ _ _ (hP1 _ _)).trans ?_
          refine (sh_comp_apply_of C _ _ _ _ (hC _ _)).trans ?_
          refine (sh_comp_apply_of P2 _ _ _ _ (hP2 _ _)).trans ?_
          refine (push_map_sec c₂.i E _ _).trans ?_
          refine congrArg (fun t => (E.hom.app _).hom t) ?_
          rw [push_obj_map_sec, op_comp, op_comp, op_comp, mapO_comp_apply, mapO_comp_apply, mapO_comp_apply]
          rfl
    _ = _ := hE _ _
    _ = _ := by
          refine (congrArg _ (pbSec_restrict d.eZ.hom _ y)).trans ?_
          rw [← mapO_comp_apply, ← op_comp]
          exact map_congr_apply _ (congrArg Quiver.Hom.op (trI_site d V)) _

/-- **The closed half of `extTr d` is the base change cell of the square `d.hi`.** -/
theorem trI_hom_app (H : EtSh Λ c₁.Z) :
    (trI Λ d).hom.app H = (bcCell Λ d.eZ.hom d.eP.hom c₁.i c₂.i d.hi).app H := by
  refine pull_hom_ext d.eP.hom (fun V y => ?_)
  refine Eq.trans ?_ (bcCell_pbSecN d.eZ.hom d.eP.hom c₁.i c₂.i d.hi H _ rfl y).symm
  rw [trI_hom_app_eq]
  exact trI_sec_gen d H
    ((pullIsoPushInv Λ d.eP).hom.app ((push c₁.i Λ).obj H)) (pullIsoPushInv_hom_pbSec d.eP ((push c₁.i Λ).obj H))
    ((pushCompIso Λ c₁.i d.eP.inv).hom.app H) (pushCompIso_hom_sec c₁.i d.eP.inv H)
    ((RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) d.hi').hom.app H) (pushCongr_hom_sec d.hi' H)
    ((pushCompIso Λ d.eZ.inv c₂.i).inv.app H) (pushCompIso_inv_sec d.eZ.inv c₂.i H)
    ((pullIsoPushInv Λ d.eZ).inv.app H) (pullIsoPushInv_inv_sec d.eZ H) V y

end TrI

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtPBC_C4_ResBC =====
section

/-!
# S4-EtPBC-C4, part 17: `bcCell` of an etale square is `pushResBC` (F1 of the bcMor compatibility)

For `c : V ⟶ X` etale and `j : U ⟶ X`, the base-change cell `bcCell` of the pullback square equals the
restriction base change `pushResBC c j`, up to the `pullIsoRes` identifications (`bcCell_res`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact.PushBC

universe u

section Site

variable {V X U : Scheme.{u}} (c : V ⟶ X) [Etale c] (j : U ⟶ X)

theorem etCompAdj_counit_left {A B : Scheme.{u}} (g : A ⟶ B) [Etale g] (T : B.Etale) :
    ((etCompAdj g).counit.app T).left = pullback.fst T.hom g := rfl

theorem etComp_map_left {A B : Scheme.{u}} (g : A ⟶ B) [Etale g] {P Q : A.Etale} (m : P ⟶ Q) :
    ((etComp g).map m).left = m.left := rfl

theorem etBC_inv_left (W : V.Etale) :
    ((etBC c j).inv.app W).left = (pullbackRightPullbackFstIso c j W.hom).hom := rfl

theorem resBC_site (T : X.Etale) :
    (etComp (pullback.snd c j)).map ((etPullCompIso (pullback.fst c j) c).inv.app T ≫
        etPullCongr pullback.condition T ≫ (etPullCompIso (pullback.snd c j) j).hom.app T) ≫
      (etCompAdj (pullback.snd c j)).counit.app ((etPull j).obj T) =
    (etBC c j).inv.app ((etPull c).obj T) ≫ (etPull j).map ((etCompAdj c).counit.app T) := by
  refine etPull_hom_ext j ?_
  simp only [etLeft_comp, etComp_map_left, etCompAdj_counit_left, etBC_inv_left]
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    etPullCompIso_hom_fst_fst, etPullCongr_left_fst, etPullCompIso_inv_fst, etPull_map_left]
  erw [pullback.lift_fst]
  erw [pullbackRightPullbackFstIso_hom_fst_assoc]
  rfl

end Site

section Res

variable {Λ : Type u} [CommRing Λ] {V X U : Scheme.{u}} (c : V ⟶ X) [Etale c] (j : U ⟶ X)

theorem res_obj_map_apply {A B : Scheme.{u}} (g : A ⟶ B) [Etale g] (G : EtSh Λ B) {W W' : A.Etaleᵒᵖ}
    (κ : W ⟶ W') (s : ((res g Λ).obj G).obj.obj W) :
    (((res g Λ).obj G).obj.map κ).hom s = (G.obj.map ((etComp g).map κ.unop).op).hom s := rfl

/-- **`bcCell` of an etale square is `pushResBC` up to `pullIsoRes`.** -/
theorem bcCell_res (G : EtSh Λ U) :
    (bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app G ≫
      (push (pullback.fst c j) Λ).map ((pullIsoRes (pullback.snd c j) Λ).hom.app G) =
    (pullIsoRes c Λ).hom.app ((push j Λ).obj G) ≫ (pushResBC c j Λ).hom.app G := by
  refine pull_hom_ext c (fun T (x : G.obj.obj (op ((etPull j).obj T))) => ?_)
  dsimp only [Functor.comp_obj]
  rw [sh_comp_apply, sh_comp_apply,
    bcCell_pbSecN (pullback.snd c j) c j (pullback.fst c j) pullback.condition G _ rfl, push_map_app_apply,
    natApplyP, pbSec_res, pbSec_res]
  refine Eq.trans ?_ (RamanujanPetersson.EtCompact.SpOne.pushResBC_sec c j G _ _).symm
  rw [push_obj_map_apply, res_obj_map_apply]
  have hs : ((etCompAdj (pullback.snd c j)).counit.app ((etPull j).obj T)).op ≫
      ((etComp (pullback.snd c j)).map (bcSite (pullback.snd c j) c j (pullback.fst c j)
        pullback.condition T).op.unop).op =
      ((etPull j).map ((etCompAdj c).counit.app T)).op ≫ ((etBC c j).inv.app ((etPull c).obj T)).op ≫
        (𝟙 ((etComp (pullback.snd c j)).obj ((etPull (pullback.fst c j)).obj ((etPull c).obj T)))).op := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Quiver.Hom.unop_op, Category.id_comp]
    exact resBC_site c j T
  exact (mapO_comp_apply G _ _ x).symm.trans ((map_congr_apply G hs x).trans
    ((mapO_comp_apply G _ _ x).trans (mapO_comp_apply G _ _ _)))

end Res

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtArith_A_LshCell =====
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

section Conj

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

theorem conj_ofNatIsoRight_id_left {L : C ⥤ D} {R R' : D ⥤ C} (adj : L ⊣ R) (i : R ≅ R') :
    conjugateEquiv (adj.ofNatIsoRight i) adj (𝟙 L) = i.inv := by
  ext d
  simp [conjugateEquiv_apply_app, Adjunction.ofNatIsoRight_counit]

theorem conj_ofNatIsoRight_id_right {L : C ⥤ D} {R R' : D ⥤ C} (adj : L ⊣ R) (k : R ≅ R') :
    conjugateEquiv adj (adj.ofNatIsoRight k) (𝟙 L) = k.hom := by
  ext d
  simp [conjugateEquiv_apply_app, Adjunction.ofNatIsoRight_unit]
  rw [← NatTrans.naturality, ← Category.assoc, Adjunction.right_triangle_components, Category.id_comp]

theorem conj_ofNatIsoRight_left {L₁ L₂ : C ⥤ D} {R₁ R₁' R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (i : R₁ ≅ R₁') (α : L₂ ⟶ L₁) :
    conjugateEquiv (adj₁.ofNatIsoRight i) adj₂ α = i.inv ≫ conjugateEquiv adj₁ adj₂ α := by
  rw [← conj_ofNatIsoRight_id_left adj₁ i, conjugateEquiv_comp, Category.comp_id]

theorem conj_leftAdjointUniq_hom {F F' : C ⥤ D} {G : D ⥤ C} (adj1 : F ⊣ G) (adj2 : F' ⊣ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq adj2).hom = 𝟙 G := by
  have h : (adj1.leftAdjointUniq adj2).hom = (conjugateEquiv adj2 adj1).symm (𝟙 G) := rfl
  rw [h, Equiv.apply_symm_apply]

theorem conj_leftAdjointUniq_inv {F F' : C ⥤ D} {G : D ⥤ C} (adj1 : F ⊣ G) (adj2 : F' ⊣ G) :
    conjugateEquiv adj1 adj2 (adj1.leftAdjointUniq adj2).inv = 𝟙 G := by
  have h : (adj1.leftAdjointUniq adj2).inv = (conjugateEquiv adj1 adj2).symm (𝟙 G) := rfl
  rw [h, Equiv.apply_symm_apply]

theorem conj_inv_of_hom {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ≅ L₁) (β : R₁ ≅ R₂) (h : conjugateEquiv adj₁ adj₂ α.hom = β.hom) :
    conjugateEquiv adj₂ adj₁ α.inv = β.inv := by
  have h2 := conjugateEquiv_comm adj₁ adj₂ (α := α.hom) (β := α.inv) α.inv_hom_id
  rw [h] at h2
  exact (Iso.hom_comp_eq_id β).mp h2

end Conj

universe u

variable {Λ : Type u} [CommRing Λ]

section LshCell

variable {U Z U' Z' : Scheme.{u}} (j : U ⟶ Z) [Etale j] (b : Z' ⟶ Z) (a : U' ⟶ U) (j' : U' ⟶ Z') [Etale j']
  (w : a ≫ j = j' ≫ b)

variable (Λ) in
/-- **The extension-by-zero base change cell** of a square `a ≫ j = j' ≫ b` (`j`, `j'` etale):
`j'_! a^* ⟶ b^* j_!`, the conjugate of the base change cell `bcCell (j', j, b, a)`. -/
def lshCell : pull a Λ ⋙ lsh j' Λ ⟶ lsh j Λ ⋙ pull b Λ :=
  (conjugateEquiv ((lshPullAdj j Λ).comp (pullAdj b Λ)) ((pullAdj a Λ).comp (lshPullAdj j' Λ))).symm
    (bcCell Λ j' j b a w)

theorem conj_lshCell :
    conjugateEquiv ((lshPullAdj j Λ).comp (pullAdj b Λ)) ((pullAdj a Λ).comp (lshPullAdj j' Λ))
      (lshCell Λ j b a j' w) = bcCell Λ j' j b a w :=
  Equiv.apply_symm_apply _ _

end LshCell

section Pieces

variable {W W' : Scheme.{u}} (e : W ≅ W')

/-- Generic form of `e^* ≅ (e⁻¹)_*` against the counit (`β` = `pushHomInv`, `P`/`P'` = `pullIsoPushInv`
abstract, so the kernel never unfolds the `eqToHom` inside `pushHomInv`). -/
theorem pullIsoPushInv_hom_counit_gen (β : push e.hom Λ ⋙ push e.inv Λ ⟶ 𝟭 (EtSh Λ W))
    (P : pull e.hom Λ ⟶ push e.inv Λ) (P' : push e.inv Λ ⟶ pull e.hom Λ) (hPP : P ≫ P' = 𝟙 _)
    (hP' : ∀ F, P'.app F = (push e.inv Λ).map ((pullAdj e.hom Λ).unit.app F) ≫ β.app ((pull e.hom Λ).obj F))
    (y : EtSh Λ W) :
    P.app ((push e.hom Λ).obj y) ≫ β.app y = (pullAdj e.hom Λ).counit.app y := by
  have hn : (push e.inv Λ).map ((push e.hom Λ).map ((pullAdj e.hom Λ).counit.app y)) ≫ β.app y =
      β.app ((pull e.hom Λ).obj ((push e.hom Λ).obj y)) ≫ (pullAdj e.hom Λ).counit.app y :=
    β.naturality ((pullAdj e.hom Λ).counit.app y)
  have hβ : β.app y = P'.app ((push e.hom Λ).obj y) ≫ (pullAdj e.hom Λ).counit.app y := by
    rw [hP', Category.assoc, ← hn, ← CategoryTheory.Functor.map_comp_assoc, Adjunction.right_triangle_components]
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ β.app y) (CategoryTheory.Functor.map_id _ _).symm)
  rw [hβ, ← Category.assoc, ← NatTrans.comp_app, hPP, NatTrans.id_app]
  exact Category.id_comp _

/-- Generic Claim 1: for an adjunction `(e⁻¹)_* ⊣ e_*` with counit `β`, an iso `P : e^* ≅ (e⁻¹)_*` of the
`pullIsoPushInv` shape is conjugate to the identity. -/
theorem conj_pullIsoPushInv_gen (β : push e.hom Λ ⋙ push e.inv Λ ⟶ 𝟭 (EtSh Λ W))
    (P : pull e.hom Λ ⟶ push e.inv Λ) (P' : push e.inv Λ ⟶ pull e.hom Λ) (hPP : P ≫ P' = 𝟙 _)
    (hP' : ∀ F, P'.app F = (push e.inv Λ).map ((pullAdj e.hom Λ).unit.app F) ≫ β.app ((pull e.hom Λ).obj F))
    (adj : push e.inv Λ ⊣ push e.hom Λ) (hε : adj.counit = β) :
    conjugateEquiv adj (pullAdj e.hom Λ) P = 𝟙 _ := by
  ext d
  rw [conjugateEquiv_apply_app, hε, ← CategoryTheory.Functor.map_comp,
    pullIsoPushInv_hom_counit_gen e β P P' hPP hP', Adjunction.right_triangle_components, NatTrans.id_app]

theorem conj_pullIsoPushInv :
    conjugateEquiv (C1.pushEquiv Λ e.symm).toAdjunction (pullAdj e.hom Λ) (pullIsoPushInv Λ e).hom = 𝟙 _ :=
  conj_pullIsoPushInv_gen e (pushHomInv Λ e).hom (pullIsoPushInv Λ e).hom (pullIsoPushInv Λ e).inv
    (pullIsoPushInv Λ e).hom_inv_id (pullIsoPushInv_inv_app e) _ rfl

theorem conj_pullIsoPushInv_inv :
    conjugateEquiv (pullAdj e.hom Λ) (C1.pushEquiv Λ e.symm).toAdjunction (pullIsoPushInv Λ e).inv = 𝟙 _ :=
  conj_inv_of_hom _ _ (pullIsoPushInv Λ e) (Iso.refl _) (conj_pullIsoPushInv e)

theorem conj_lshIsoPush :
    conjugateEquiv (C1.pushEquiv Λ e).toAdjunction (lshPullAdj e.hom Λ) (lshIsoPush Λ e).hom =
      (pullIsoPushInv Λ e).inv := by
  have h1 := conj_leftAdjointUniq_hom (lshPullAdj e.hom Λ)
    ((C1.pushEquiv Λ e).toAdjunction.ofNatIsoRight (pullIsoPushInv Λ e).symm)
  rw [conj_ofNatIsoRight_left, Iso.symm_inv] at h1
  exact (Iso.hom_comp_eq_id _).mp h1

theorem conj_lshIsoPush_inv :
    conjugateEquiv (lshPullAdj e.hom Λ) (C1.pushEquiv Λ e).toAdjunction (lshIsoPush Λ e).inv =
      (pullIsoPushInv Λ e).hom :=
  conj_inv_of_hom _ _ (lshIsoPush Λ e) (pullIsoPushInv Λ e).symm (conj_lshIsoPush e)

theorem conj_lshCompIso {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) [Etale a] [Etale b] :
    conjugateEquiv ((lshPullAdj a Λ).comp (lshPullAdj b Λ)) (lshPullAdj (a ≫ b) Λ)
      (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) a b).hom = (pullCompIso Λ a b).inv := by
  have h1 := conj_leftAdjointUniq_hom (lshPullAdj (a ≫ b) Λ)
    (((lshPullAdj a Λ).comp (lshPullAdj b Λ)).ofNatIsoRight (pullCompIso Λ a b).symm)
  rw [conj_ofNatIsoRight_left, Iso.symm_inv] at h1
  exact (Iso.hom_comp_eq_id _).mp h1

theorem conj_lshCompIso_inv {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) [Etale a] [Etale b] :
    conjugateEquiv (lshPullAdj (a ≫ b) Λ) ((lshPullAdj a Λ).comp (lshPullAdj b Λ))
      (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) a b).inv = (pullCompIso Λ a b).hom :=
  conj_inv_of_hom _ _ _ (pullCompIso Λ a b).symm (conj_lshCompIso a b)

theorem conj_lshCongr {A B : Scheme.{u}} {f f' : A ⟶ B} [Etale f] [Etale f'] (h : f = f') :
    conjugateEquiv (lshPullAdj f' Λ) (lshPullAdj f Λ) (RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) h).hom =
      (pullCongr Λ h).inv := by
  have h1 := conj_leftAdjointUniq_hom (lshPullAdj f Λ) ((lshPullAdj f' Λ).ofNatIsoRight (pullCongr Λ h).symm)
  rw [conj_ofNatIsoRight_left, Iso.symm_inv] at h1
  exact (Iso.hom_comp_eq_id _).mp h1

theorem conj_lshCongr_inv {A B : Scheme.{u}} {f f' : A ⟶ B} [Etale f] [Etale f'] (h : f = f') :
    conjugateEquiv (lshPullAdj f Λ) (lshPullAdj f' Λ) (RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) h).inv =
      (pullCongr Λ h).hom :=
  conj_inv_of_hom _ _ _ (pullCongr Λ h).symm (conj_lshCongr h)

end Pieces

section LshPullBC

variable {V X U : Scheme.{u}} (c : V ⟶ X) [Etale c] (j : U ⟶ X)

theorem conj_lshPullBC_inv :
    conjugateEquiv ((lshPullAdj c Λ).comp (pullAdj j Λ))
      ((pullAdj (pullback.fst c j) Λ).comp (lshPullAdj (pullback.snd c j) Λ)) (lshPullBC Λ c j).inv =
      bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition := by
  have e1 : conjugateEquiv ((lshPullAdj c Λ).comp (pullAdj j Λ)) ((lshAdj c Λ).comp (pullAdj j Λ)) (𝟙 _) =
      Functor.whiskerLeft (push j Λ) (pullIsoRes c Λ).hom := by
    have h := conjugateEquiv_whiskerRight (lshPullAdj c Λ) (lshAdj c Λ) (pullAdj j Λ) (𝟙 (lsh c Λ))
    rw [Functor.whiskerRight_id'] at h
    rw [h, lshPullAdj, conj_ofNatIsoRight_id_left, Iso.symm_inv]
  have e2 := conj_leftAdjointUniq_inv ((lshAdj c Λ).comp (pullAdj j Λ))
    (((pullAdj (pullback.fst c j) Λ).comp (lshAdj (pullback.snd c j) Λ)).ofNatIsoRight
      (PushBC.pushResBC c j Λ).symm)
  have e3 := conj_ofNatIsoRight_id_left ((pullAdj (pullback.fst c j) Λ).comp (lshAdj (pullback.snd c j) Λ))
    (PushBC.pushResBC c j Λ).symm
  have e4 : conjugateEquiv ((pullAdj (pullback.fst c j) Λ).comp (lshAdj (pullback.snd c j) Λ))
      ((pullAdj (pullback.fst c j) Λ).comp (lshPullAdj (pullback.snd c j) Λ)) (𝟙 _) =
      Functor.whiskerRight (pullIsoRes (pullback.snd c j) Λ).inv (push (pullback.fst c j) Λ) := by
    have h := conjugateEquiv_whiskerLeft (lshAdj (pullback.snd c j) Λ) (lshPullAdj (pullback.snd c j) Λ)
      (pullAdj (pullback.fst c j) Λ) (𝟙 (lsh (pullback.snd c j) Λ))
    rw [Functor.whiskerLeft_id'] at h
    rw [h, lshPullAdj, conj_ofNatIsoRight_id_right, Iso.symm_hom]
  have hs : conjugateEquiv ((lshPullAdj c Λ).comp (pullAdj j Λ))
      ((pullAdj (pullback.fst c j) Λ).comp (lshPullAdj (pullback.snd c j) Λ)) (lshPullBC Λ c j).inv =
      conjugateEquiv ((lshPullAdj c Λ).comp (pullAdj j Λ)) ((lshAdj c Λ).comp (pullAdj j Λ)) (𝟙 _) ≫
      conjugateEquiv ((lshAdj c Λ).comp (pullAdj j Λ))
        (((pullAdj (pullback.fst c j) Λ).comp (lshAdj (pullback.snd c j) Λ)).ofNatIsoRight
          (PushBC.pushResBC c j Λ).symm) (lshPullBC Λ c j).inv ≫
      conjugateEquiv (((pullAdj (pullback.fst c j) Λ).comp (lshAdj (pullback.snd c j) Λ)).ofNatIsoRight
          (PushBC.pushResBC c j Λ).symm) ((pullAdj (pullback.fst c j) Λ).comp (lshAdj (pullback.snd c j) Λ))
        (𝟙 _) ≫
      conjugateEquiv ((pullAdj (pullback.fst c j) Λ).comp (lshAdj (pullback.snd c j) Λ))
        ((pullAdj (pullback.fst c j) Λ).comp (lshPullAdj (pullback.snd c j) Λ)) (𝟙 _) := by
    simp only [conjugateEquiv_comp, Category.comp_id, Category.id_comp]
  have e2' : conjugateEquiv ((lshAdj c Λ).comp (pullAdj j Λ))
        (((pullAdj (pullback.fst c j) Λ).comp (lshAdj (pullback.snd c j) Λ)).ofNatIsoRight
          (PushBC.pushResBC c j Λ).symm) (lshPullBC Λ c j).inv = 𝟙 _ := e2
  rw [hs, e1, e2', e3, e4, Iso.symm_inv, Category.id_comp]
  refine NatTrans.ext (funext fun G => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [← Category.assoc, ← C4.bcCell_res, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app]
  exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- **`lshPullBC` is the extension-by-zero base change cell** of the pullback square. -/
theorem lshPullBC_inv_eq :
    (lshPullBC Λ c j).inv = lshCell Λ c j (pullback.fst c j) (pullback.snd c j) pullback.condition :=
  (conjugateEquiv _ _).injective (by rw [conj_lshPullBC_inv, conj_lshCell])

end LshPullBC

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PasteH =====
section

/-!
# Horizontal pasting of base change cells and vertical pasting of extension-by-zero cells

`bcCell_pasteH`: base change cells paste along the push direction (sections, like `paste_nested`).
`lshPaste`: extension-by-zero cells `lshCell` paste along the pull direction (via conjugates and
`bcCell_pasteH`). `cubeJ_gen`: two such pastings of the same outer square agree.
All schemes and maps are variables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

variable (Λ) in
/-- `g_* ⋙ f_* ≅ (gf)_*` for a flexible composite `gf = g ≫ f`. -/
def pushCompIso' {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (e : gf = g ≫ f) :
    push g Λ ⋙ push f Λ ≅ push gf Λ :=
  pushCompIso Λ g f ≪≫ RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) e.symm

theorem conj_pullCompIso {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) :
    conjugateEquiv ((pullAdj f Λ).comp (pullAdj g Λ)) (pullAdj (g ≫ f) Λ) (pullCompIso Λ g f).hom =
      (pushCompIso Λ g f).hom := by
  have h1 := conj_leftAdjointUniq_hom (pullAdj (g ≫ f) Λ)
    (((pullAdj f Λ).comp (pullAdj g Λ)).ofNatIsoRight (pushCompIso Λ g f))
  rw [conj_ofNatIsoRight_left] at h1
  exact (Iso.inv_comp_eq_id _).mp h1

theorem conj_pullCompIso' {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (e : gf = g ≫ f) :
    conjugateEquiv ((pullAdj f Λ).comp (pullAdj g Λ)) (pullAdj gf Λ) (pullCompIso' Λ g f gf e).hom =
      (pushCompIso' Λ g f gf e).hom := by
  subst e
  have h0 : (pullCompIso' Λ g f (g ≫ f) rfl).hom = (pullCompIso Λ g f).hom := by
    simp [pullCompIso', pullCongr]
  have h0' : (pushCompIso' Λ g f (g ≫ f) rfl).hom = (pushCompIso Λ g f).hom := by
    simp [pushCompIso', RamanujanPetersson.EtLeray.pushCongr]
  rw [h0, h0']
  exact conj_pullCompIso g f

section PasteH

variable {X Y W Xs Ys Ws : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (ιW : Ws ⟶ W)
  (h₁ : X ⟶ Y) (h₂ : Y ⟶ W) (h₁' : Xs ⟶ Ys) (h₂' : Ys ⟶ Ws)
  (w₁ : h₁' ≫ ιY = ιX ≫ h₁) (w₂ : h₂' ≫ ιW = ιY ≫ h₂)
  (h : X ⟶ W) (h' : Xs ⟶ Ws) (e : h = h₁ ≫ h₂) (e' : h' = h₁' ≫ h₂') (w : h' ≫ ιW = ιX ≫ h)

/-- The site identity behind `bcCell_pasteH`. -/
theorem site_pasteH (V : W.Etale) :
    (bcSite ιX ιY h₁ h₁' w₁ ((etPull h₂).obj V)).op ≫ (((etPull h₁').map (bcSite ιY ιW h₂ h₂' w₂ V)).op ≫
      (etPullCompHom' h₁' h₂' h' e' ((etPull ιW).obj V)).op) =
    ((etPull ιX).map (etPullCompHom' h₁ h₂ h e V)).op ≫ (bcSite ιX ιW h h' w V).op := by
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, Quiver.Hom.unop_op]
  refine etPull3_hom_ext ιX h₁ h₂ ?_
  simp only [etLeft_comp, Category.assoc, etPull_map_left_fst_r, bcSite_fst_r, bcSite_fst, etPullCompHom'_fst_r,
    etPullCompHom'_fst]

end PasteH

section LshPaste

end LshPaste

section CubeJ

end CubeJ

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsGenB =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (generic B): the cube of base change morphisms

Two squares `β : R ⋙ Ld ⟶ Lc ⋙ R'`, `β₁ : R₁ ⋙ Ld₁ ⟶ Lc₁ ⋙ R₁'` related by transports
`γ : R ⋙ Sd ⟶ Sc ⋙ R₁`, `γ' : R' ⋙ Sd' ⟶ Sc' ⋙ R₁'`, `θc : Lc ⋙ Sc' ⟶ Sc ⋙ Lc₁`, `θd : Ld ⋙ Sd' ⟶ Sd ⋙ Ld₁`:
if the cube of cells commutes (one pointwise identity), the cube of derived base change morphisms commutes
(**`bcCube`**; `bcMorGen_paste_tr` + `bcMorGen_transport` + `bcMorGen_paste`). This is the σ-square of every
derived piece of `keyIso` once that piece is a `bcMorGen` (KsGenA).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtPBC.C1

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  {C₁ : Type u₅} [Category.{v₅} C₁] [Abelian C₁] {D₁ : Type u₆} [Category.{v₆} D₁] [Abelian D₁]
  {C₁' : Type u₇} [Category.{v₇} C₁'] [Abelian C₁'] {D₁' : Type u₈} [Category.{v₈} D₁'] [Abelian D₁']
  [HasInjectiveResolutions C] [HasInjectiveResolutions C'] [HasInjectiveResolutions C₁]
  [HasInjectiveResolutions C₁']
  {R : C ⥤ D} [R.Additive] {R' : C' ⥤ D'} [R'.Additive] {R₁ : C₁ ⥤ D₁} [R₁.Additive]
  {R₁' : C₁' ⥤ D₁'} [R₁'.Additive]
  {Lc : C ⥤ C'} [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms]
  {Ld : D ⥤ D'} [Ld.Additive] [Ld.PreservesHomology]
  {Lc₁ : C₁ ⥤ C₁'} [Lc₁.Additive] [Lc₁.PreservesHomology] [Lc₁.PreservesMonomorphisms]
  {Ld₁ : D₁ ⥤ D₁'} [Ld₁.Additive] [Ld₁.PreservesHomology]
  {Sc : C ⥤ C₁} [Sc.Additive] [Sc.PreservesHomology] [Sc.PreservesMonomorphisms]
  {Sd : D ⥤ D₁} [Sd.Additive] [Sd.PreservesHomology]
  {Sc' : C' ⥤ C₁'} [Sc'.Additive] [Sc'.PreservesHomology] [Sc'.PreservesMonomorphisms]
  {Sd' : D' ⥤ D₁'} [Sd'.Additive] [Sd'.PreservesHomology]
  [(Sc ⋙ Lc₁).PreservesHomology] [(Sc ⋙ Lc₁).PreservesMonomorphisms] [(Lc ⋙ Sc').PreservesHomology]
  [(Lc ⋙ Sc').PreservesMonomorphisms] [(Ld ⋙ Sd').PreservesHomology] [(Sd ⋙ Ld₁).PreservesHomology]
  (β : R ⋙ Ld ⟶ Lc ⋙ R') (β₁ : R₁ ⋙ Ld₁ ⟶ Lc₁ ⋙ R₁') (γ : R ⋙ Sd ⟶ Sc ⋙ R₁) (γ' : R' ⋙ Sd' ⟶ Sc' ⋙ R₁')
  (θc : Lc ⋙ Sc' ⟶ Sc ⋙ Lc₁) (θd : Ld ⋙ Sd' ⟶ Sd ⋙ Ld₁)

/-- **The cube of derived base change morphisms** (generic). -/
theorem bcCube
    (hcell : ∀ X : C, θd.app (R.obj X) ≫ Ld₁.map (γ.app X) ≫ β₁.app (Sc.obj X) =
      Sd'.map (β.app X) ≫ γ'.app (Lc.obj X) ≫ R₁'.map (θc.app X)) (q : ℕ) (Y : C) :
    θd.app ((R.rightDerived q).obj Y) ≫ Ld₁.map (bcMorGen R R₁ Sc Sd γ q Y) ≫
        bcMorGen R₁ R₁' Lc₁ Ld₁ β₁ q (Sc.obj Y) =
      Sd'.map (bcMorGen R R' Lc Ld β q Y) ≫ bcMorGen R' R₁' Sc' Sd' γ' q (Lc.obj Y) ≫
        (R₁'.rightDerived q).map (θc.app Y) := by
  let β₀ : R ⋙ (Ld ⋙ Sd') ⟶ (Sc ⋙ Lc₁) ⋙ R₁' :=
    pasteβ R R' R₁' Lc Ld β Sc' Sd' γ' ≫ Functor.whiskerRight θc R₁'
  have hs : SqHom R R₁' β₀ (pasteβ R R₁ R₁' Sc Sd γ Lc₁ Ld₁ β₁) (𝟙 (Sc ⋙ Lc₁)) θd := fun X => by
    simp only [β₀, pasteβ_app, NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.assoc]
    erw [Category.comp_id]
    exact hcell X
  have hs2 : SqHom R R₁' (pasteβ R R' R₁' Lc Ld β Sc' Sd' γ') β₀ θc (𝟙 (Ld ⋙ Sd')) := fun X => by
    simp only [β₀, NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app, Category.id_comp]
  have h1 := bcMorGen_paste_tr R R₁ R₁' Sc Sd γ Lc₁ Ld₁ β₁ β₀ (𝟙 _) θd hs q Y
  have h2 := bcMorGen_transport R R₁' (pasteβ R R' R₁' Lc Ld β Sc' Sd' γ') β₀ θc (𝟙 _) hs2 q Y
  rw [NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id] at h1
  rw [NatTrans.id_app, Category.id_comp] at h2
  rw [h1, h2, bcMorGen_paste, Category.assoc]

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtLeray_NatN1 =====
section

/-!
# S4-EtLeray, part 20: naturality in `N` of the dimension shift

`f : N ⟶ N'`, injective resolutions `P`, `P'`, `φ : P ⟶ P'` over `f` (`hφ`).
* `qcMap`: `Qc P ⟶ Qc P'`; `presQMap`: the morphism of presentations `N ↪ P⁰ ↠ Qc P`;
* `deltaQ_nat`: the connecting maps `Ext^k(X, Qc) → Ext^(k+1)(X, N)` are natural;
* `shMap φ : shCx P ⟶ shCx P'`;
* `midIso`, `mid_nat`: the middle part of `dsIso` is natural;
* **`dsIso_nat`**: `R^(q+1)(qcMap) ≫ dsIso P' = dsIso P ≫ R^(q+2)(f)`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {N N' : C} (P : InjectiveResolution N) (P' : InjectiveResolution N') (f : N ⟶ N')
  (φ : P.cocomplex ⟶ P'.cocomplex) (hφ : P.ι.f 0 ≫ φ.f 0 = f ≫ P'.ι.f 0)

/-- `Qc P ⟶ Qc P'` induced by `φ`. -/
def qcMap : Qc P ⟶ Qc P' := cokernel.map (P.ι.f 0) (P'.ι.f 0) f (φ.f 0) hφ

@[reassoc (attr := simp)]
theorem π_qcMap : cokernel.π (P.ι.f 0) ≫ qcMap P P' f φ hφ = φ.f 0 ≫ cokernel.π (P'.ι.f 0) :=
  cokernel.π_desc _ _ _

/-- The morphism of presentations `presQ P ⟶ presQ P'`. -/
def presQMap : presQ P ⟶ presQ P' where
  τ₁ := f
  τ₂ := φ.f 0
  τ₃ := qcMap P P' f φ hφ
  comm₁₂ := hφ.symm
  comm₂₃ := (π_qcMap P P' f φ hφ).symm

section Ext

variable [HasExt.{w} C]

/-- The connecting maps are natural: `δ_P'(x ∘ qcMap) = δ_P(x) ∘ f`. -/
theorem deltaQ_nat (X : C) (k k' : ℕ) (h : k + 1 = k') (x : Ext X (Qc P) k) :
    deltaQ X P' k k' h (x.comp (Ext.mk₀ (qcMap P P' f φ hφ)) (add_zero k)) =
      (deltaQ X P k k' h x).comp (Ext.mk₀ f) (add_zero k') := by
  subst h
  rw [deltaQ_apply, deltaQ_apply]
  exact (Ext.comp_assoc_of_second_deg_zero x (Ext.mk₀ (qcMap P P' f φ hφ))
      (presQ_shortExact P').extClass rfl).trans
    ((congrArg (fun z => x.comp z rfl) ((presQ_shortExact P).extClass_naturality
      (presQ_shortExact P') (presQMap P P' f φ hφ)).symm).trans
      (Ext.comp_assoc_of_third_deg_zero x (presQ_shortExact P).extClass (Ext.mk₀ f) rfl).symm)

end Ext

/-- `φ` shifted: `shCx P ⟶ shCx P'`. -/
def shMap : shCx P ⟶ shCx P' :=
  CochainComplex.ofHom (fun q => φ.f (q + 1)) (fun q => by
    rw [shCx_d, shCx_d]; exact φ.comm (q + 1) (q + 2))

theorem shMap_f (q : ℕ) : (shMap P P' φ).f q = φ.f (q + 1) := rfl

theorem dQ_φ : dQ P ≫ φ.f 1 = qcMap P P' f φ hφ ≫ dQ P' := by
  refine (cancel_epi (cokernel.π (P.ι.f 0))).1 ?_
  rw [π_dQ_assoc, π_qcMap_assoc, π_dQ]
  exact (φ.comm 0 1).symm

theorem dQ_shMap : dQ P ≫ (shMap P P' φ).f 0 = qcMap P P' f φ hφ ≫ dQ P' :=
  dQ_φ P P' f φ hφ

section Homology

variable {E : Type u'} [Category.{v'} E] [Abelian E] {ι : Type*} {c : ComplexShape ι}

set_option backward.isDefEq.respectTransparency false in
/-- `homologyIsoSc'` is natural. -/
@[reassoc]
theorem homologyIsoSc'_hom_nat {K L : HomologicalComplex E c} (ψ : K ⟶ L) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) :
    HomologicalComplex.homologyMap ψ j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' E c i j k).map ψ) := by
  show ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor E c j).map ψ) ≫
      ShortComplex.homologyMap (L.isoSc' i j k hi hk).hom =
    ShortComplex.homologyMap (K.isoSc' i j k hi hk).hom ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' E c i j k).map ψ)
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  congr 1
  exact (HomologicalComplex.natIsoSc' E c i j k hi hk).hom.naturality ψ

@[reassoc]
theorem homologyIsoSc'_inv_nat {K L : HomologicalComplex E c} (ψ : K ⟶ L) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) :
    ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' E c i j k).map ψ) ≫
        (L.homologyIsoSc' i j k hi hk).inv =
      (K.homologyIsoSc' i j k hi hk).inv ≫ HomologicalComplex.homologyMap ψ j := by
  rw [Iso.comp_inv_eq, Category.assoc, homologyIsoSc'_hom_nat, Iso.inv_hom_id_assoc]

end Homology

variable {D : Type u'} [Category.{v'} D] [Abelian D] (R : C ⥤ D) [R.Additive]

/-- The middle part of `dsIso`: `H^(q+1)(R shCx) ≅ H^(q+2)(R P)`. -/
def midIso (q : ℕ) : ((R.mapHomologicalComplex _).obj (shCx P)).homology (q + 1) ≅
    ((R.mapHomologicalComplex _).obj P.cocomplex).homology (q + 2) :=
  ((R.mapHomologicalComplex _).obj (shCx P)).homologyIsoSc' q (q + 1) (q + 2) (by simp)
      (by simp only [CochainComplex.next]; rfl) ≪≫
    ShortComplex.homologyMapIso (scIso P R q) ≪≫
    (((R.mapHomologicalComplex _).obj P.cocomplex).homologyIsoSc' (q + 1) (q + 2) (q + 3) (by simp)
      (by simp only [CochainComplex.next]; rfl)).symm

omit [Abelian D] [R.Additive] in
theorem iso5_hom {X₁ X₂ X₃ X₄ X₅ X₆ : D} (a : X₁ ≅ X₂) (b : X₂ ≅ X₃) (c : X₃ ≅ X₄) (d : X₅ ≅ X₄)
    (e : X₆ ≅ X₅) : (a ≪≫ b ≪≫ c ≪≫ d.symm ≪≫ e.symm).hom = a.hom ≫ (b ≪≫ c ≪≫ d.symm).hom ≫ e.inv := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]

theorem dsIso_hom [HasInjectiveResolutions C] (q : ℕ) : (dsIso P R q).hom =
    ((shRes P).isoRightDerivedObj R (q + 1)).hom ≫ (midIso P R q).hom ≫
      (P.isoRightDerivedObj R (q + 2)).inv :=
  iso5_hom _ _ _ _ _

@[reassoc]
theorem scIso_nat (q : ℕ) :
    ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' D _ q (q + 1) (q + 2)).map
        ((R.mapHomologicalComplex _).map (shMap P P' φ))) ≫
        ShortComplex.homologyMap (scIso P' R q).hom =
      ShortComplex.homologyMap (scIso P R q).hom ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' D _ (q + 1) (q + 2) (q + 3)).map
          ((R.mapHomologicalComplex _).map φ)) := by
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  congr 1
  ext <;> (try simp [scIso, shMap_f]) <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

@[reassoc]
theorem mid_nat (q : ℕ) :
    HomologicalComplex.homologyMap ((R.mapHomologicalComplex _).map (shMap P P' φ)) (q + 1) ≫
        (midIso P' R q).hom =
      (midIso P R q).hom ≫ HomologicalComplex.homologyMap ((R.mapHomologicalComplex _).map φ) (q + 2) := by
  simp only [midIso, Iso.trans_hom, Iso.symm_hom, ShortComplex.homologyMapIso_hom, Category.assoc]
  rw [homologyIsoSc'_hom_nat_assoc, scIso_nat_assoc, homologyIsoSc'_inv_nat]

variable [HasInjectiveResolutions C]

/-- `R^(q+1)` of `qcMap`, computed on the shifted resolutions. -/
@[reassoc]
theorem rder_qcMap (q : ℕ) :
    (R.rightDerived (q + 1)).map (qcMap P P' f φ hφ) ≫ ((shRes P').isoRightDerivedObj R (q + 1)).hom =
      ((shRes P).isoRightDerivedObj R (q + 1)).hom ≫
        HomologicalComplex.homologyMap ((R.mapHomologicalComplex _).map (shMap P P' φ)) (q + 1) := by
  have h0 : (shRes P).ι.f 0 = dQ P := ι_f0 P
  have h0' : (shRes P').ι.f 0 = dQ P' := ι_f0 P'
  exact InjectiveResolution.isoRightDerivedObj_hom_naturality _ _ _ _
    (by rw [h0, h0']; exact dQ_shMap P P' f φ hφ) R (q + 1)

/-- **Naturality of the dimension shift**: `R^(q+1)(qcMap) ≫ dsIso P' = dsIso P ≫ R^(q+2)(f)`. -/
theorem dsIso_nat (q : ℕ) :
    (R.rightDerived (q + 1)).map (qcMap P P' f φ hφ) ≫ (dsIso P' R q).hom =
      (dsIso P R q).hom ≫ (R.rightDerived (q + 2)).map f := by
  have h2 : (P.isoRightDerivedObj R (q + 2)).inv ≫ (R.rightDerived (q + 2)).map f =
      HomologicalComplex.homologyMap ((R.mapHomologicalComplex _).map φ) (q + 2) ≫
        (P'.isoRightDerivedObj R (q + 2)).inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality f P P' φ hφ R (q + 2)
  rw [dsIso_hom, dsIso_hom]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ((midIso P' R q).hom ≫ (P'.isoRightDerivedObj R (q + 2)).inv))
    (rder_qcMap P P' f φ hφ R q)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (((shRes P).isoRightDerivedObj R (q + 1)).hom ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun x => ((shRes P).isoRightDerivedObj R (q + 1)).hom ≫
    (x ≫ (P'.isoRightDerivedObj R (q + 2)).inv)) (mid_nat P P' φ R q)).trans ?_
  refine (congrArg (((shRes P).isoRightDerivedObj R (q + 1)).hom ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun x => ((shRes P).isoRightDerivedObj R (q + 1)).hom ≫ ((midIso P R q).hom ≫ x))
    h2.symm).trans ?_
  refine (congrArg (((shRes P).isoRightDerivedObj R (q + 1)).hom ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  exact (Category.assoc _ _ _).symm

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_NatN2 =====
section

/-!
# S4-EtLeray, part 21: naturality in `N` of `R¹ N ≅ coker(Rπ)` and of row `1`

`f : N ⟶ N'`, `φ : P ⟶ P'` over `f`.
* `paste3`, `iso3_hom`: pasting three squares;
* `cMap`: `coker(Rπ_P) ⟶ coker(Rπ_P')`;
* **`r1Iso_nat`**: `R¹(f) ≫ r1Iso P' = r1Iso P ≫ cMap`;
* `row1Coker_beta1`: `row1Coker (β w) = Φ w`;
* **`row1Coker_nat`**: `row1Coker_P' (x ∘ cMap) = row1Coker_P (x) ∘ f`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v u v' u'

section Paste

variable {D : Type u'} [Category.{v'} D]

/-- Pasting three commutative squares. -/
theorem paste3 {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : D} (a₁ : X₁ ⟶ X₂) (a₂ : X₂ ⟶ X₃) (a₃ : X₃ ⟶ X₄)
    (b₁ : Y₁ ⟶ Y₂) (b₂ : Y₂ ⟶ Y₃) (b₃ : Y₃ ⟶ Y₄) (v₁ : X₁ ⟶ Y₁) (v₂ : X₂ ⟶ Y₂) (v₃ : X₃ ⟶ Y₃)
    (v₄ : X₄ ⟶ Y₄) (h₁ : v₁ ≫ b₁ = a₁ ≫ v₂) (h₂ : v₂ ≫ b₂ = a₂ ≫ v₃) (h₃ : v₃ ≫ b₃ = a₃ ≫ v₄) :
    v₁ ≫ b₁ ≫ b₂ ≫ b₃ = (a₁ ≫ a₂ ≫ a₃) ≫ v₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

theorem iso3_hom {X₁ X₂ X₃ X₄ : D} (a : X₁ ≅ X₂) (b : X₂ ≅ X₃) (c : X₃ ≅ X₄) :
    (a ≪≫ b ≪≫ c).hom = a.hom ≫ b.hom ≫ c.hom := rfl

end Paste

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {N N' : C} (P : InjectiveResolution N) (P' : InjectiveResolution N') (f : N ⟶ N')
  (φ : P.cocomplex ⟶ P'.cocomplex) (hφ : P.ι.f 0 ≫ φ.f 0 = f ≫ P'.ι.f 0)

section R1

variable [HasInjectiveResolutions C] (R : C ⥤ D) [R.Additive]

theorem Rπ_qcMap : Rπ P R ≫ R.map (qcMap P P' f φ hφ) = R.map (φ.f 0) ≫ Rπ P' R := by
  simp only [Rπ, ← R.map_comp, π_qcMap]

/-- `coker(Rπ_P) ⟶ coker(Rπ_P')`. -/
def cMap : cokernel (Rπ P R) ⟶ cokernel (Rπ P' R) :=
  cokernel.map _ _ (R.map (φ.f 0)) (R.map (qcMap P P' f φ hφ)) (Rπ_qcMap P P' f φ hφ R)

@[reassoc (attr := simp)]
theorem π_cMap : cokernel.π (Rπ P R) ≫ cMap P P' f φ hφ R =
    R.map (qcMap P P' f φ hφ) ≫ cokernel.π (Rπ P' R) :=
  cokernel.π_desc _ _ _

theorem h1_commi : R.map (qcMap P P' f φ hφ) ≫ R.map (dQ P') = R.map (dQ P) ≫ R.map (φ.f 1) := by
  rw [← R.map_comp, ← R.map_comp, dQ_φ]

variable [PreservesFiniteLimits R]

/-- The left homology map data of `R(φ)` on `R P⁰ → R P¹ → R P²` for `h1Data`. -/
def h1MapData : ShortComplex.LeftHomologyMapData
    ((HomologicalComplex.shortComplexFunctor' D _ 0 1 2).map ((R.mapHomologicalComplex _).map φ))
    (h1Data P R) (h1Data P' R) where
  φK := R.map (qcMap P P' f φ hφ)
  φH := cMap P P' f φ hφ R
  commi := h1_commi P P' f φ hφ R
  commf' := by
    refine (cancel_mono (h1Data P' R).i).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((h1Data P R).f' ≫ ·) (h1_commi P P' f φ hφ R)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ R.map (φ.f 1)) (h1Data P R).f'_i).trans ?_
    refine (((HomologicalComplex.shortComplexFunctor' D _ 0 1 2).map
      ((R.mapHomologicalComplex _).map φ)).comm₁₂.symm.trans ?_)
    refine (congrArg (((HomologicalComplex.shortComplexFunctor' D _ 0 1 2).map
      ((R.mapHomologicalComplex _).map φ)).τ₁ ≫ ·) (h1Data P' R).f'_i.symm).trans ?_
    exact (Category.assoc _ _ _).symm
  commπ := π_cMap P P' f φ hφ R

/-- **Naturality of `R¹ N ≅ coker(Rπ)`**. -/
theorem r1Iso_nat :
    (R.rightDerived 1).map f ≫ (r1Iso P' R).hom = (r1Iso P R).hom ≫ cMap P P' f φ hφ R := by
  rw [show (r1Iso P' R).hom = _ from iso3_hom _ _ _, show (r1Iso P R).hom = _ from iso3_hom _ _ _]
  exact paste3 _ _ _ _ _ _ _ _ _ _
    (InjectiveResolution.isoRightDerivedObj_hom_naturality f P P' φ hφ R 1)
    (homologyIsoSc'_hom_nat ((R.mapHomologicalComplex _).map φ) 0 1 2 _ _)
    (h1MapData P P' f φ hφ R).homologyMap_comm

end R1

section Row1

variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable (A : D)

theorem row1Coker_beta1 (hN : ∀ q : ℕ, IsZero ((R.rightDerived (q + 2)).obj N)) [Injective (R.obj N)]
    (m : ℕ) (w : Ext A (R.obj (Qc P)) m) :
    row1Coker adj A P hN m (beta1 A P m w) = phi1 adj A P m w := by
  simp only [row1Coker, AddEquiv.trans_apply]
  rw [show (QuotientAddGroup.quotientKerEquivOfSurjective _ (beta1_surjective adj A P m)).symm
      (beta1 A P m w) = (w : Ext A (R.obj (Qc P)) m ⧸ (beta1 A P (R := R) m).ker) from
    (AddEquiv.symm_apply_eq _).2 rfl]
  rfl

/-- **Naturality of row `1`**: `row1Coker_P' (x ∘ cMap) = row1Coker_P (x) ∘ f`. -/
theorem row1Coker_nat (hN : ∀ q : ℕ, IsZero ((R.rightDerived (q + 2)).obj N)) [Injective (R.obj N)]
    (hN' : ∀ q : ℕ, IsZero ((R.rightDerived (q + 2)).obj N')) [Injective (R.obj N')]
    (m : ℕ) (x : Ext A (cokernel (Rπ P R)) m) :
    row1Coker adj A P' hN' m (x.comp (Ext.mk₀ (cMap P P' f φ hφ R)) (add_zero m)) =
      (row1Coker adj A P hN m x).comp (Ext.mk₀ f) (add_zero (m + 1)) := by
  obtain ⟨w, rfl⟩ := beta1_surjective adj A P m x
  have hb : (beta1 A P m w).comp (Ext.mk₀ (cMap P P' f φ hφ R)) (add_zero m) =
      beta1 A P' m (w.comp (Ext.mk₀ (R.map (qcMap P P' f φ hφ))) (add_zero m)) := by
    rw [beta1_apply, beta1_apply, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, π_cMap]
  rw [hb, row1Coker_beta1, row1Coker_beta1, phi1_apply, phi1_apply, edge_comp_mk₀]
  have hd := deltaQ_nat P P' f φ hφ (L.obj A) m (m + 1) rfl (edge adj A (Qc P) m w)
  rw [deltaQ_apply, deltaQ_apply] at hd
  exact hd

end Row1

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_NatN3 =====
section

/-!
# S4-EtLeray, part 22: `rowEquiv` and `lerayRowEquiv` are natural in `N`

For `f : N ⟶ N'` (both satisfying the one-row hypotheses):
* **`rowEquiv_nat`**: `rowEquiv_N' (x ∘ R^(j+1) f) = rowEquiv_N (x) ∘ f`;
* **`lerayRowEquiv_nat`**: `lerayRowEquiv_N' (x ∘ R^i f) = lerayRowEquiv_N (x) ∘ f`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable (A : D)

/-- **`rowEquiv` is natural in `N`**. -/
theorem rowEquiv_nat : ∀ (j : ℕ) {N N' : C} (f : N ⟶ N') (hI : Injective (R.obj N))
    (hI' : Injective (R.obj N')) (hN : ∀ q : ℕ, q ≠ j → IsZero ((R.rightDerived (q + 1)).obj N))
    (hN' : ∀ q : ℕ, q ≠ j → IsZero ((R.rightDerived (q + 1)).obj N')) (m : ℕ)
    (x : Ext A ((R.rightDerived (j + 1)).obj N) m),
    rowEquiv adj A j N' hI' hN' m (x.comp (Ext.mk₀ ((R.rightDerived (j + 1)).map f)) (add_zero m)) =
      (rowEquiv adj A j N hI hN m x).comp (Ext.mk₀ f) (add_zero _)
  | 0, N, N', f, hI, hI', hN, hN', m, x => by
    haveI := hI
    haveI := hI'
    have key : (x.comp (Ext.mk₀ ((R.rightDerived 1).map f)) (add_zero m)).comp
        (Ext.mk₀ (r1Iso (injectiveResolution N') R).hom) (add_zero m) =
        (x.comp (Ext.mk₀ (r1Iso (injectiveResolution N) R).hom) (add_zero m)).comp
          (Ext.mk₀ (cMap _ _ f _ (InjectiveResolution.desc_commutes_zero f (injectiveResolution N')
            (injectiveResolution N)) R)) (add_zero m) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
        Ext.mk₀_comp_mk₀, r1Iso_nat]
    show row1Coker adj A (injectiveResolution N') (fun q => hN' (q + 1) (by omega)) m
        ((x.comp (Ext.mk₀ ((R.rightDerived 1).map f)) (add_zero m)).comp
          (Ext.mk₀ (r1Iso (injectiveResolution N') R).hom) (add_zero m)) =
      (row1Coker adj A (injectiveResolution N) (fun q => hN (q + 1) (by omega)) m
        (x.comp (Ext.mk₀ (r1Iso (injectiveResolution N) R).hom) (add_zero m))).comp
          (Ext.mk₀ f) (add_zero _)
    rw [key]
    exact row1Coker_nat _ _ f _ _ adj A _ _ m _
  | j + 1, N, N', f, hI, hI', hN, hN', m, x => by
    haveI := hI
    haveI := hI'
    haveI : R.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
    have hds : (R.rightDerived (j + 1 + 1)).map f ≫ (dsIso (injectiveResolution N') R j).inv =
        (dsIso (injectiveResolution N) R j).inv ≫ (R.rightDerived (j + 1)).map
          (qcMap _ _ f _ (InjectiveResolution.desc_commutes_zero f (injectiveResolution N')
            (injectiveResolution N))) := by
      rw [Iso.comp_inv_eq, Category.assoc, dsIso_nat, Iso.inv_hom_id_assoc]
    have key : (x.comp (Ext.mk₀ ((R.rightDerived (j + 1 + 1)).map f)) (add_zero m)).comp
        (Ext.mk₀ (dsIso (injectiveResolution N') R j).inv) (add_zero m) =
        (x.comp (Ext.mk₀ (dsIso (injectiveResolution N) R j).inv) (add_zero m)).comp
          (Ext.mk₀ ((R.rightDerived (j + 1)).map (qcMap _ _ f _
            (InjectiveResolution.desc_commutes_zero f (injectiveResolution N')
              (injectiveResolution N))))) (add_zero m) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
        Ext.mk₀_comp_mk₀, hds]
    show deltaEquiv (L.obj A) (injectiveResolution N') (m + j) (m + (j + 1 + 1)) (by omega)
        (rowEquiv adj A j (Qc (injectiveResolution N'))
          (injective_RQc (injectiveResolution N') R (hN' 0 (by omega)))
          (fun q hq => (hN' (q + 1) (by omega)).of_iso (dsIso (injectiveResolution N') R q)) m
          ((x.comp (Ext.mk₀ ((R.rightDerived (j + 1 + 1)).map f)) (add_zero m)).comp
            (Ext.mk₀ (dsIso (injectiveResolution N') R j).inv) (add_zero m))) =
      (deltaEquiv (L.obj A) (injectiveResolution N) (m + j) (m + (j + 1 + 1)) (by omega)
        (rowEquiv adj A j (Qc (injectiveResolution N))
          (injective_RQc (injectiveResolution N) R (hN 0 (by omega)))
          (fun q hq => (hN (q + 1) (by omega)).of_iso (dsIso (injectiveResolution N) R q)) m
          (x.comp (Ext.mk₀ (dsIso (injectiveResolution N) R j).inv) (add_zero m)))).comp
          (Ext.mk₀ f) (add_zero _)
    rw [key, rowEquiv_nat j _ _ _ _ _ m]
    exact deltaQ_nat _ _ f _ _ (L.obj A) (m + j + 1) (m + (j + 1 + 1)) (by omega) _

/-- **`lerayRowEquiv` is natural in `N`**: `lerayRowEquiv_N' (x ∘ R^i f) = lerayRowEquiv_N (x) ∘ f`. -/
theorem lerayRowEquiv_nat : ∀ (i : ℕ) {N N' : C} (f : N ⟶ N')
    (hN : ∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N')) (m : ℕ)
    (x : Ext A ((R.rightDerived i).obj N) m),
    lerayRowEquiv adj A i N' hN' m (x.comp (Ext.mk₀ ((R.rightDerived i).map f)) (add_zero m)) =
      (lerayRowEquiv adj A i N hN m x).comp (Ext.mk₀ f) (add_zero _)
  | 0, N, N', f, hN, hN', m, x => by
    show edge adj A N' m ((x.comp (Ext.mk₀ ((R.rightDerived 0).map f)) (add_zero m)).comp
        (Ext.mk₀ (R.rightDerivedZeroIsoSelf.app N').hom) (add_zero m)) =
      (edge adj A N m (x.comp (Ext.mk₀ (R.rightDerivedZeroIsoSelf.app N).hom) (add_zero m))).comp
        (Ext.mk₀ f) (add_zero _)
    rw [← edge_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      show (R.rightDerived 0).map f ≫ (R.rightDerivedZeroIsoSelf.app N').hom =
        (R.rightDerivedZeroIsoSelf.app N).hom ≫ R.map f from R.rightDerivedZeroIsoSelf.hom.naturality f]
  | j + 1, N, N', f, hN, hN', m, x => rowEquiv_nat adj A j f _ _ _ _ m x

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_NatM =====
section

/-!
# S4-EtLeray, part 19: transport of `Ext` along exact functors; edge and `δ` under transport

* `injPres Y`, `injPres_shortExact`: `Y ↪ I(Y) ↠ coker` (`I(Y)` injective);
* `ext_succ_eq_comp`: every class in `Ext^(n+1)(X, Y)` is `y ∘ δ` for `y ∈ Ext^n(X, coker)`;
* **`mapEF_mapEF`**: `(x.mapExactFunctor F).mapExactFunctor G = x.mapExactFunctor (F ⋙ G)`;
* **`mk₀_comp_mapEF`**: for `α : F ≅ G`, `α_X ∘ G(x) = F(x) ∘ α_Y` (`mapExactFunctor` is natural in the functor);
* transport data `eC : C ⥤ C'`, `eD : D ⥤ D'` exact, `αL : L ⋙ eC ≅ eD ⋙ L'`, `αR : R ⋙ eD ≅ eC ⋙ R'`,
  compatible with the counits (`hε`): `tD`, `tC` (transport of `Ext^n(A, R N)` and `Ext^n(L A, N)`);
* **`edge_transport`**: `edge' (tD x) = tC (edge x)`; **`tC_comp_extClass`**: `tC (x ∘ δ_S) = tC x ∘ δ_(eC S)`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v u v' u' v'' u''

section MapEF

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasExt.{w} C']
variable {C'' : Type u''} [Category.{v''} C''] [Abelian C''] [HasExt.{w} C'']

/-- `Y ↪ I(Y) ↠ coker`. -/
abbrev injPres (Y : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)

omit [HasExt.{w} C] in
theorem injPres_shortExact (Y : C) : (injPres Y).ShortExact where
  exact := ShortComplex.exact_cokernel (Injective.ι Y)

attribute [local instance] Ext.subsingleton_of_injective

theorem ext_succ_eq_comp {X Y : C} {n : ℕ} (x : Ext X Y (n + 1)) :
    ∃ y : Ext X (cokernel (Injective.ι Y)) n, y.comp (injPres_shortExact Y).extClass rfl = x :=
  have : Injective (injPres Y).X₂ := (inferInstance : Injective (Injective.under Y))
  Ext.covariant_sequence_exact₁ X (injPres_shortExact Y) x (Subsingleton.elim _ _) rfl

variable (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **`mapExactFunctor` is functorial**: `G(F(x)) = (F ⋙ G)(x)`. -/
theorem mapEF_mapEF (G : C' ⥤ C'') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X : C} : ∀ (n : ℕ) {Y : C} (x : Ext X Y n),
      (x.mapExactFunctor F).mapExactFunctor G = x.mapExactFunctor (F ⋙ G)
  | 0, Y, x => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    simp only [Ext.mapExactFunctor_mk₀]
    rfl
  | n + 1, Y, x => by
    obtain ⟨y, rfl⟩ := ext_succ_eq_comp x
    have he : (((injPres_shortExact Y).extClass).mapExactFunctor F).mapExactFunctor G =
        ((injPres_shortExact Y).extClass).mapExactFunctor (F ⋙ G) :=
      (congrArg (Ext.mapExactFunctor G) (Ext.mapExactFunctor_extClass F (injPres_shortExact Y))).trans
        ((Ext.mapExactFunctor_extClass G ((injPres_shortExact Y).map_of_exact F)).trans
          (Ext.mapExactFunctor_extClass (F ⋙ G) (injPres_shortExact Y)).symm)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, mapEF_mapEF G n y, he]

variable {F} {G : C ⥤ C'} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **`mapExactFunctor` is natural in the functor**: `α_X ∘ G(x) = F(x) ∘ α_Y` for `α : F ≅ G`. -/
theorem mk₀_comp_mapEF (α : F ≅ G) {X : C} : ∀ (n : ℕ) {Y : C} (x : Ext X Y n),
    (Ext.mk₀ (α.hom.app X)).comp (x.mapExactFunctor G) (zero_add n) =
      (x.mapExactFunctor F).comp (Ext.mk₀ (α.hom.app Y)) (add_zero n)
  | 0, Y, x => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    simp only [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, α.hom.naturality]
  | n + 1, Y, x => by
    obtain ⟨y, rfl⟩ := ext_succ_eq_comp x
    have hnat := ((injPres_shortExact Y).map_of_exact F).extClass_naturality
      ((injPres_shortExact Y).map_of_exact G) ((injPres Y).mapNatTrans α.hom)
    rw [Ext.mapExactFunctor_comp G, Ext.mapExactFunctor_comp F,
      ← Ext.comp_assoc (a := n + 1) (Ext.mk₀ (α.hom.app X)) (y.mapExactFunctor G)
        ((injPres_shortExact Y).extClass.mapExactFunctor G) (zero_add n) rfl (by omega),
      mk₀_comp_mapEF α n y, Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mapExactFunctor_extClass G, Ext.mapExactFunctor_extClass F]
    exact congrArg (fun z => (y.mapExactFunctor F).comp z rfl) hnat.symm

end MapEF

section Transport

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D] [EnoughInjectives D]
variable {C' : Type u''} [Category.{v''} C'] [Abelian C'] [HasExt.{w} C']
variable {D' : Type*} [Category D'] [Abelian D'] [HasExt.{w} D']
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) {L' : D' ⥤ C'} {R' : C' ⥤ D'} (adj' : L' ⊣ R')
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
variable [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
variable (eC : C ⥤ C') [eC.Additive] [PreservesFiniteLimits eC] [PreservesFiniteColimits eC]
variable (eD : D ⥤ D') [eD.Additive] [PreservesFiniteLimits eD] [PreservesFiniteColimits eD]
variable (αL : L ⋙ eC ≅ eD ⋙ L') (αR : R ⋙ eD ≅ eC ⋙ R')

/-- Transport of `Ext^n(A, R N)` to `Ext^n(eD A, R'(eC N))`. -/
def tD (A : D) (N : C) (n : ℕ) (x : Ext A (R.obj N) n) : Ext (eD.obj A) (R'.obj (eC.obj N)) n :=
  (x.mapExactFunctor eD).comp (Ext.mk₀ (αR.hom.app N)) (add_zero n)

/-- Transport of `Ext^n(L A, N)` to `Ext^n(L'(eD A), eC N)`. -/
def tC (A : D) (N : C) (n : ℕ) (y : Ext (L.obj A) N n) : Ext (L'.obj (eD.obj A)) (eC.obj N) n :=
  (Ext.mk₀ (αL.inv.app A)).comp (y.mapExactFunctor eC) (zero_add n)

/-- **Edge maps commute with transport** (counits compatible: `hε`). -/
theorem edge_transport
    (hε : ∀ N : C, L'.map (αR.hom.app N) ≫ adj'.counit.app (eC.obj N) =
      αL.inv.app (R.obj N) ≫ eC.map (adj.counit.app N))
    (A : D) (N : C) (n : ℕ) (x : Ext A (R.obj N) n) :
    edge adj' (eD.obj A) (eC.obj N) n (tD eC eD αR A N n x) = tC eC eD αL A N n (edge adj A N n x) := by
  have h2 := mk₀_comp_mapEF αL.symm n x
  simp only [Iso.symm_hom] at h2
  simp only [edge_apply, tD, tC, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, mapEF_mapEF]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hε, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero (x.mapExactFunctor (eD ⋙ L')), ← h2, Ext.comp_assoc_of_third_deg_zero]

/-- **`δ` commutes with transport**: `tC (y ∘ δ_S) = tC y ∘ δ_(eC S)`. -/
theorem tC_comp_extClass (A : D) {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (y : Ext (L.obj A) S.X₃ n) :
    tC eC eD αL A S.X₁ (n + 1) (y.comp hS.extClass rfl) =
      (tC eC eD αL A S.X₃ n y).comp (hS.map_of_exact eC).extClass rfl := by
  simp only [tC, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)).symm

end Transport

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_TrA =====
section

/-!
# S4-EtLeray, part 23: injective resolutions along an exact functor

`eC : C ⥤ C'` exact, preserving injectives; `P` an injective resolution of `N`.
* `ePres eC P`: `eC P` as an injective resolution of `eC N`; `ePres_ι_f0`;
* `eQc eC P : eC (Qc P) ≅ Qc (ePres eC P)`; `map_π_eQc`;
* `presQIso eC P : (presQ P).map eC ≅ presQ (ePres eC P)`;
* `extClass_ePres`, **`deltaQ_ePres`**: the connecting map of `ePres` is `eC` of the old one.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] {C' : Type u'} [Category.{v'} C'] [Abelian C']
variable (eC : C ⥤ C') [eC.Additive] [PreservesFiniteLimits eC] [PreservesFiniteColimits eC]
  [eC.PreservesInjectiveObjects]
variable {N : C} (P : InjectiveResolution N)

/-- `eC P`, an injective resolution of `eC N`. -/
def ePres : InjectiveResolution (eC.obj N) where
  cocomplex := (eC.mapHomologicalComplex _).obj P.cocomplex
  injective n := eC.injective_obj_of_injective (P.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex eC (ComplexShape.up ℕ) 0).inv.app N ≫
    (eC.mapHomologicalComplex _).map P.ι
  quasiIso := inferInstance

theorem ePres_ι_f0 : (ePres eC P).ι.f 0 = eC.map (P.ι.f 0) := by
  first
  | exact Category.id_comp _
  | simp [ePres]

/-- `eC (Qc P) ≅ Qc (ePres eC P)`. -/
def eQc : eC.obj (Qc P) ≅ Qc (ePres eC P) :=
  PreservesCokernel.iso eC (P.ι.f 0) ≪≫ cokernelIsoOfEq (ePres_ι_f0 eC P).symm

@[reassoc]
theorem map_π_eQc :
    eC.map (cokernel.π (P.ι.f 0)) ≫ (eQc eC P).hom = cokernel.π ((ePres eC P).ι.f 0) :=
  (PreservesCokernel.π_iso_hom_assoc (G := eC) (f := P.ι.f 0)
    (cokernelIsoOfEq (ePres_ι_f0 eC P).symm).hom).trans (π_comp_cokernelIsoOfEq_hom _)

/-- `eC (N ↪ P⁰ ↠ Qc P) ≅ (eC N ↪ eC P⁰ ↠ Qc (ePres P))`. -/
def presQIso : (presQ P).map eC ≅ presQ (ePres eC P) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eQc eC P)
    ((Category.id_comp _).trans ((ePres_ι_f0 eC P).trans (Category.comp_id _).symm))
    ((Category.id_comp _).trans (map_π_eQc eC P).symm)

variable [HasExt.{w} C']

theorem extClass_ePres :
    (Ext.mk₀ (eQc eC P).hom).comp (presQ_shortExact (ePres eC P)).extClass (zero_add 1) =
      ((presQ_shortExact P).map_of_exact eC).extClass := by
  have h := ((presQ_shortExact P).map_of_exact eC).extClass_naturality
    (presQ_shortExact (ePres eC P)) (presQIso eC P).hom
  exact h.symm.trans (Ext.comp_mk₀_id _)

/-- **The connecting map of `ePres P` is `eC` of the connecting map of `P`.** -/
theorem deltaQ_ePres (X : C') (k k' : ℕ) (h : k + 1 = k') (z : Ext X (eC.obj (Qc P)) k) :
    deltaQ X (ePres eC P) k k' h (z.comp (Ext.mk₀ (eQc eC P).hom) (add_zero k)) =
      z.comp ((presQ_shortExact P).map_of_exact eC).extClass h := by
  rw [deltaQ_apply]
  exact (Ext.comp_assoc_of_second_deg_zero z _ _ h).trans
    (congrArg (fun e => z.comp e h) (extClass_ePres eC P))

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_TrB =====
section

/-!
# S4-EtLeray, part 24: the transport isomorphisms `trIso i N : eD (R^i N) ≅ R'^i (eC N)`

`eC : C ⥤ C'`, `eD : D ⥤ D'` exact (`eC` preserves injectives), `αR : R ⋙ eD ≅ eC ⋙ R'`.
* `trIso 0 N`: `eD (R⁰ N) ≅ eD (R N) ≅ R' (eC N) ≅ R'⁰ (eC N)`;
* `trIso 1 N`: through `r1Iso`, cokernels and `ePres`;
* `trIso (j+2) N`: through `dsIso` (dimension shift), `eQc` and `ePres`.
* `trIso_one_r1Iso`, `trIso_succ_dsIso`: the compatibilities with the chosen resolution of `eC N`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe v u v' u' v'' u'' v''' u'''

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {C' : Type u''} [Category.{v''} C'] [Abelian C'] [EnoughInjectives C']
variable {D' : Type u'''} [Category.{v'''} D'] [Abelian D']
variable {R : C ⥤ D} {R' : C' ⥤ D'} [R.Additive] [R'.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteLimits R']
variable (eC : C ⥤ C') [eC.Additive] [PreservesFiniteLimits eC] [PreservesFiniteColimits eC]
  [eC.PreservesInjectiveObjects]
variable (eD : D ⥤ D') [eD.Additive] [PreservesFiniteLimits eD] [PreservesFiniteColimits eD]
variable (αR : R ⋙ eD ≅ eC ⋙ R')

/-- Degree `0`. -/
def trIso0 (N : C) : eD.obj ((R.rightDerived 0).obj N) ≅ (R'.rightDerived 0).obj (eC.obj N) :=
  eD.mapIso (R.rightDerivedZeroIsoSelf.app N) ≪≫ αR.app N ≪≫
    (R'.rightDerivedZeroIsoSelf.app (eC.obj N)).symm

theorem Rπ_c1 {N : C} (P : InjectiveResolution N) :
    eD.map (Rπ P R) ≫ (αR.app (Qc P) ≪≫ R'.mapIso (eQc eC P)).hom =
      (αR.app (P.cocomplex.X 0)).hom ≫ Rπ (ePres eC P) R' :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ R'.map (eQc eC P).hom) (αR.hom.naturality (cokernel.π (P.ι.f 0)))).trans
      ((Category.assoc _ _ _).trans (congrArg (αR.hom.app (P.cocomplex.X 0) ≫ ·)
        ((R'.map_comp _ _).symm.trans (congrArg R'.map (map_π_eQc eC P))))))

/-- `coker (eD (Rπ P)) ≅ coker (R'π (ePres P))`. -/
def c1 {N : C} (P : InjectiveResolution N) : cokernel (eD.map (Rπ P R)) ≅ cokernel (Rπ (ePres eC P) R') :=
  cokernel.mapIso (eD.map (Rπ P R)) (Rπ (ePres eC P) R') (αR.app (P.cocomplex.X 0))
    (αR.app (Qc P) ≪≫ R'.mapIso (eQc eC P)) (Rπ_c1 eC eD αR P)

@[reassoc]
theorem π_c1 {N : C} (P : InjectiveResolution N) :
    cokernel.π (eD.map (Rπ P R)) ≫ (c1 eC eD αR P).hom =
      (αR.hom.app (Qc P) ≫ R'.map (eQc eC P).hom) ≫ cokernel.π (Rπ (ePres eC P) R') :=
  cokernel.π_desc _ _ _

/-- Degree `1`. -/
def trIso1 (N : C) : eD.obj ((R.rightDerived 1).obj N) ≅ (R'.rightDerived 1).obj (eC.obj N) :=
  eD.mapIso (r1Iso (injectiveResolution N) R) ≪≫ PreservesCokernel.iso eD (Rπ (injectiveResolution N) R) ≪≫
    c1 eC eD αR (injectiveResolution N) ≪≫ (r1Iso (ePres eC (injectiveResolution N)) R').symm

/-- **The transport isomorphisms** `eD (R^i N) ≅ R'^i (eC N)`. -/
def trIso : (i : ℕ) → (N : C) → eD.obj ((R.rightDerived i).obj N) ≅ (R'.rightDerived i).obj (eC.obj N)
  | 0, N => trIso0 eC eD αR N
  | 1, N => trIso1 eC eD αR N
  | j + 2, N => eD.mapIso (dsIso (injectiveResolution N) R j).symm ≪≫ trIso (j + 1) (Qc (injectiveResolution N)) ≪≫
      (R'.rightDerived (j + 1)).mapIso (eQc eC (injectiveResolution N)) ≪≫
      dsIso (ePres eC (injectiveResolution N)) R' j

theorem trIso_zero_hom (N : C) : (trIso eC eD αR 0 N).hom =
    eD.map (R.rightDerivedZeroIsoSelf.hom.app N) ≫ αR.hom.app N ≫
      R'.rightDerivedZeroIsoSelf.inv.app (eC.obj N) := rfl

/-- The comparison map `ePres P ⟶ injectiveResolution (eC N)` over `𝟙`. -/
abbrev eDesc {N : C} (P : InjectiveResolution N) :
    (ePres eC P).cocomplex ⟶ (injectiveResolution (eC.obj N)).cocomplex :=
  InjectiveResolution.desc (𝟙 (eC.obj N)) (injectiveResolution (eC.obj N)) (ePres eC P)

/-- `eC (Qc P) ⟶ Qc (injectiveResolution (eC N))`. -/
abbrev eQcMap {N : C} (P : InjectiveResolution N) :
    eC.obj (Qc P) ⟶ Qc (injectiveResolution (eC.obj N)) :=
  (eQc eC P).hom ≫ qcMap (ePres eC P) (injectiveResolution (eC.obj N)) (𝟙 _) (eDesc eC P)
    (InjectiveResolution.desc_commutes_zero _ _ _)

theorem r1Iso_ePres (N : C) :
    (r1Iso (ePres eC (injectiveResolution N)) R').inv ≫ (r1Iso (injectiveResolution (eC.obj N)) R').hom =
      cMap (ePres eC (injectiveResolution N)) (injectiveResolution (eC.obj N)) (𝟙 _)
        (eDesc eC (injectiveResolution N)) (InjectiveResolution.desc_commutes_zero _ _ _) R' := by
  rw [Iso.inv_comp_eq, ← r1Iso_nat, CategoryTheory.Functor.map_id, Category.id_comp]

theorem dsIso_ePres (N : C) (j : ℕ) :
    (dsIso (ePres eC (injectiveResolution N)) R' j).hom ≫ (dsIso (injectiveResolution (eC.obj N)) R' j).inv =
      (R'.rightDerived (j + 1)).map (qcMap (ePres eC (injectiveResolution N)) (injectiveResolution (eC.obj N))
        (𝟙 _) (eDesc eC (injectiveResolution N)) (InjectiveResolution.desc_commutes_zero _ _ _)) := by
  rw [Iso.comp_inv_eq, dsIso_nat, CategoryTheory.Functor.map_id, Category.comp_id]

/-- `trIso 1` against the chosen resolution of `eC N`. -/
theorem trIso_one_r1Iso (N : C) :
    (trIso eC eD αR 1 N).hom ≫ (r1Iso (injectiveResolution (eC.obj N)) R').hom =
      eD.map (r1Iso (injectiveResolution N) R).hom ≫
        ((PreservesCokernel.iso eD (Rπ (injectiveResolution N) R)).hom ≫ (c1 eC eD αR (injectiveResolution N)).hom) ≫
          cMap (ePres eC (injectiveResolution N)) (injectiveResolution (eC.obj N)) (𝟙 _)
            (eDesc eC (injectiveResolution N)) (InjectiveResolution.desc_commutes_zero _ _ _) R' := by
  rw [← r1Iso_ePres]
  show (_ ≫ _ ≫ _ ≫ _) ≫ _ = _
  simp only [Category.assoc]
  rfl

/-- `trIso (j+2)` against the chosen resolution of `eC N`. -/
theorem trIso_succ_dsIso (N : C) (j : ℕ) :
    (trIso eC eD αR (j + 1 + 1) N).hom ≫ (dsIso (injectiveResolution (eC.obj N)) R' j).inv =
      eD.map (dsIso (injectiveResolution N) R j).inv ≫ (trIso eC eD αR (j + 1) (Qc (injectiveResolution N))).hom ≫
        (R'.rightDerived (j + 1)).map (eQcMap eC (injectiveResolution N)) := by
  rw [Functor.map_comp, ← dsIso_ePres]
  show (_ ≫ _ ≫ _ ≫ _) ≫ _ = _
  simp only [Category.assoc]
  rfl

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtArith_A_TrBcA =====
section

/-!
# S4-EtArith-A, part P5a(i): the transport isomorphisms are base change morphisms (degrees 0, 1)

`eC : C ⥤ C'` exact preserving injectives, `eD : D ⥤ D'` exact, `αR : R ⋙ eD ≅ eC ⋙ R'`.
* `bcMorGen_ePres`: `bcMorGen R R' eC eD αR.hom q N` computed with `I` and `ePres eC I` (the lift is `𝟙` up to
  homotopy): `eD H^q(R I) ≅ H^q(eD R I) ⟶ H^q(R' eC I)` by `betaCx`;
* `bcMorGen_ePres_cls`: its value on the class of a cocycle `k` is the class of `eD k ≫ αR`;
* `r1Iso_cls`: `r1Iso` sends the class of `R(dQ)` to `cokernel.π (Rπ)`; `eQc_dQ`;
* **`trIso_zero_eq`**, **`trIso_one_eq`**: `(trIso eC eD αR i N).hom = bcMorGen R R' eC eD αR.hom i N`, `i = 0, 1`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1

universe v u v' u' v'' u'' v''' u'''

section R1

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

set_option backward.isDefEq.respectTransparency false in
/-- **`r1Iso` on the class of `R(dQ)`.** -/
theorem r1Iso_cls {N : C} (P : InjectiveResolution N) (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R]
    (hk : RdQ P R ≫ ((R.mapHomologicalComplex _).obj P.cocomplex).d 1 (1 + 1) = 0) :
    ((R.mapHomologicalComplex _).obj P.cocomplex).liftCycles (RdQ P R) (1 + 1) (CochainComplex.next ℕ 1) hk ≫
      ((R.mapHomologicalComplex _).obj P.cocomplex).homologyπ 1 ≫ (P.isoRightDerivedObj R 1).inv ≫
      (r1Iso P R).hom = cokernel.π (Rπ P R) := by
  have e1 : ((R.mapHomologicalComplex _).obj P.cocomplex).liftCycles (RdQ P R) (1 + 1)
      (CochainComplex.next ℕ 1) hk ≫ (((R.mapHomologicalComplex _).obj P.cocomplex).cyclesIsoSc' 0 1 2
        (CochainComplex.prev_nat_succ 0) (CochainComplex.next ℕ 1)).hom =
      (S01 P R).liftCycles (RdQ P R) (RdQ_g P R) := by
    rw [← cancel_mono (S01 P R).iCycles, Category.assoc, HomologicalComplex.cyclesIsoSc'_hom_iCycles,
      HomologicalComplex.liftCycles_i, ShortComplex.liftCycles_i]
  have e2 : (h1Data P R).liftK (RdQ P R) (RdQ_g P R) = 𝟙 _ := by
    rw [← cancel_mono (h1Data P R).i, ShortComplex.LeftHomologyData.liftK_i, Category.id_comp]
    rfl
  simp only [r1Iso, Iso.trans_hom, Iso.inv_hom_id_assoc, HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    reassoc_of% e1, ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,
    ShortComplex.LeftHomologyData.liftCycles_comp_cyclesIso_hom_assoc, e2, Category.id_comp]
  rfl

end R1

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {C' : Type u''} [Category.{v''} C'] [Abelian C'] [EnoughInjectives C']
variable {D' : Type u'''} [Category.{v'''} D'] [Abelian D']
variable {R : C ⥤ D} {R' : C' ⥤ D'} [R.Additive] [R'.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteLimits R']
variable (eC : C ⥤ C') [eC.Additive] [PreservesFiniteLimits eC] [PreservesFiniteColimits eC]
  [eC.PreservesInjectiveObjects]
variable (eD : D ⥤ D') [eD.Additive] [PreservesFiniteLimits eD] [PreservesFiniteColimits eD]
variable (αR : R ⋙ eD ≅ eC ⋙ R')

/-- `eC (Qc P) ≅ Qc (ePres P)` against `dQ`. -/
theorem eQc_dQ {N : C} (P : InjectiveResolution N) : (eQc eC P).hom ≫ dQ (ePres eC P) = eC.map (dQ P) := by
  refine (cancel_epi (eC.map (cokernel.π (P.ι.f 0)))).1 ?_
  rw [map_π_eQc_assoc]
  exact (π_dQ (ePres eC P)).trans ((congrArg eC.map (π_dQ P)).symm.trans (eC.map_comp _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The lift `eC I ⟶ ePres eC I` is `𝟙` up to homotopy. -/
theorem homologyMap_betaCx_liftLc {N : C} (I : InjectiveResolution N) (q : ℕ) :
    HomologicalComplex.homologyMap (betaCx R R' eC eD αR.hom I.cocomplex ≫
      (R'.mapHomologicalComplex _).map (liftLc eC I (ePres eC I))) q =
    HomologicalComplex.homologyMap (betaCx R R' eC eD αR.hom I.cocomplex) q := by
  have h : Homotopy (liftLc eC I (ePres eC I)) (𝟙 _) :=
    descRHomotopy (E := (ExRes.ofInj I).map eC) _ _ (by
      change eC.map (I.ι.f 0) ≫ (liftLc eC I (ePres eC I)).f 0 = eC.map (I.ι.f 0) ≫ 𝟙 _
      rw [liftLc_f_zero, ePres_ι_f0, Category.comp_id])
  rw [((R'.mapHomotopy h).compLeft (betaCx R R' eC eD αR.hom I.cocomplex)).homologyMap_eq q,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- **`bcMorGen` computed with `I` and `ePres eC I`.** -/
theorem bcMorGen_ePres {N : C} (I : InjectiveResolution N) (q : ℕ) :
    bcMorGen R R' eC eD αR.hom q N =
      eD.map (I.isoRightDerivedObj R q).hom ≫
        (EtLeray.homologyMapIso eD ((R.mapHomologicalComplex _).obj I.cocomplex) q).inv ≫
        HomologicalComplex.homologyMap (betaCx R R' eC eD αR.hom I.cocomplex) q ≫
        ((ePres eC I).isoRightDerivedObj R' q).inv := by
  rw [bcMorGen_eq R R' eC eD αR.hom q I (ePres eC I), bcMorRes, homologyMap_betaCx_liftLc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **`bcMorGen` on the class of a cocycle** (resolutions `I`, `ePres eC I`). -/
theorem bcMorGen_ePres_cls {N : C} (I : InjectiveResolution N) (p : ℕ) {Y : D}
    (k : Y ⟶ ((R.mapHomologicalComplex _).obj I.cocomplex).X p)
    (hk : k ≫ ((R.mapHomologicalComplex _).obj I.cocomplex).d p (p + 1) = 0)
    (hk2 : (eD.map k ≫ αR.hom.app (I.cocomplex.X p)) ≫
      ((R'.mapHomologicalComplex _).obj (ePres eC I).cocomplex).d p (p + 1) = 0) :
    eD.map (((R.mapHomologicalComplex _).obj I.cocomplex).liftCycles k (p + 1) (CochainComplex.next ℕ p) hk ≫
        ((R.mapHomologicalComplex _).obj I.cocomplex).homologyπ p ≫ (I.isoRightDerivedObj R p).inv) ≫
      bcMorGen R R' eC eD αR.hom p N =
    ((R'.mapHomologicalComplex _).obj (ePres eC I).cocomplex).liftCycles
        (eD.map k ≫ αR.hom.app (I.cocomplex.X p)) (p + 1) (CochainComplex.next ℕ p) hk2 ≫
      ((R'.mapHomologicalComplex _).obj (ePres eC I).cocomplex).homologyπ p ≫
      ((ePres eC I).isoRightDerivedObj R' p).inv := by
  have hk' : eD.map k ≫ ((eD.mapHomologicalComplex _).obj ((R.mapHomologicalComplex _).obj I.cocomplex)).d
      p (p + 1) = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp, hk, Functor.map_zero]
  have e1 := map_liftCycles_homologyπ_cx eD ((R.mapHomologicalComplex _).obj I.cocomplex) p (p + 1)
    (CochainComplex.next ℕ p) k hk hk'
  have e2 := liftCycles_homologyπ_homologyMap (betaCx R R' eC eD αR.hom I.cocomplex) p (p + 1)
    (CochainComplex.next ℕ p) (eD.map k) hk' hk2
  rw [bcMorGen_ePres eC eD αR I p]
  simp only [Functor.map_comp, Category.assoc]
  rw [← eD.map_comp_assoc (I.isoRightDerivedObj R p).inv, Iso.inv_hom_id, eD.map_id, Category.id_comp,
    ← eD.map_comp_assoc, reassoc_of% e1, reassoc_of% e2]
  rfl

/-- **Degree `0`.** -/
theorem trIso_zero_eq (N : C) : (trIso eC eD αR 0 N).hom = bcMorGen R R' eC eD αR.hom 0 N := by
  rw [trIso_zero_hom, Functor.rightDerivedZeroIsoSelf_inv, ← bcMorGen_zero R R' eC eD αR.hom N,
    ← eD.map_comp_assoc, Functor.rightDerivedZeroIsoSelf_hom_inv_id_app, eD.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **Degree `1`.** -/
theorem trIso_one_eq (N : C) : (trIso eC eD αR 1 N).hom = bcMorGen R R' eC eD αR.hom 1 N := by
  have hk : RdQ (injectiveResolution N) R ≫
      ((R.mapHomologicalComplex _).obj (injectiveResolution N).cocomplex).d 1 (1 + 1) = 0 :=
    RdQ_g (injectiveResolution N) R
  have hk' : RdQ (ePres eC (injectiveResolution N)) R' ≫
      ((R'.mapHomologicalComplex _).obj (ePres eC (injectiveResolution N)).cocomplex).d 1 (1 + 1) = 0 :=
    RdQ_g (ePres eC (injectiveResolution N)) R'
  have hT' := r1Iso_cls (ePres eC (injectiveResolution N)) R' hk'
  obtain ⟨T, hTe⟩ : ∃ T, T = ((R.mapHomologicalComplex _).obj (injectiveResolution N).cocomplex).liftCycles
      (RdQ (injectiveResolution N) R) (1 + 1) (CochainComplex.next ℕ 1) hk ≫
      ((R.mapHomologicalComplex _).obj (injectiveResolution N).cocomplex).homologyπ 1 ≫
      ((injectiveResolution N).isoRightDerivedObj R 1).inv := ⟨_, rfl⟩
  have hT : T ≫ (r1Iso (injectiveResolution N) R).hom = cokernel.π (Rπ (injectiveResolution N) R) := by
    rw [hTe, Category.assoc, Category.assoc]
    exact r1Iso_cls (injectiveResolution N) R hk
  have hTi : T = cokernel.π (Rπ (injectiveResolution N) R) ≫ (r1Iso (injectiveResolution N) R).inv := by
    rw [← hT, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : Epi T := by rw [hTi]; infer_instance
  have hx : (αR.hom.app (Qc (injectiveResolution N)) ≫ R'.map (eQc eC (injectiveResolution N)).hom) ≫
      RdQ (ePres eC (injectiveResolution N)) R' =
      eD.map (RdQ (injectiveResolution N) R) ≫ αR.hom.app ((injectiveResolution N).cocomplex.X 1) := by
    have hn := αR.hom.naturality (dQ (injectiveResolution N))
    simp only [Functor.comp_map] at hn
    rw [Category.assoc, RdQ, RdQ, ← R'.map_comp, eQc_dQ, hn]
  have hk2 : (eD.map (RdQ (injectiveResolution N) R) ≫ αR.hom.app ((injectiveResolution N).cocomplex.X 1)) ≫
      ((R'.mapHomologicalComplex _).obj (ePres eC (injectiveResolution N)).cocomplex).d 1 (1 + 1) = 0 := by
    rw [← hx, Category.assoc, hk', comp_zero]
  rw [← cancel_epi (eD.map T)]
  rw [hTe, bcMorGen_ePres_cls eC eD αR (injectiveResolution N) 1 (RdQ (injectiveResolution N) R) hk hk2, ← hTe]
  have hL : eD.map T ≫ (trIso eC eD αR 1 N).hom =
      (αR.hom.app (Qc (injectiveResolution N)) ≫ R'.map (eQc eC (injectiveResolution N)).hom) ≫
        cokernel.π (Rπ (ePres eC (injectiveResolution N)) R') ≫ (r1Iso (ePres eC (injectiveResolution N)) R').inv := by
    have h0 : (trIso eC eD αR 1 N).hom = eD.map (r1Iso (injectiveResolution N) R).hom ≫
        (PreservesCokernel.iso eD (Rπ (injectiveResolution N) R)).hom ≫ (c1 eC eD αR (injectiveResolution N)).hom ≫
          (r1Iso (ePres eC (injectiveResolution N)) R').inv := rfl
    rw [h0, ← eD.map_comp_assoc, hT, PreservesCokernel.π_iso_hom_assoc, π_c1_assoc, Category.assoc]
  rw [hL, ← hT']
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
  rw [← Category.assoc (αR.hom.app _), HomologicalComplex.comp_liftCycles_assoc,
    EtCompact.liftCycles_eq_of_eq _ _ _ _ hx _ hk2]

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsGenA =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (generic A): the closed core of `keyIso` is a base change morphism

For `Lc : C ⥤ C'` exact preserving injectives, `κ : Lc ⋙ R' ≅ H`, `e : H ≅ R ⋙ Ld` with `Ld` exact, the
composite `R^q R' (Lc Y) ≅ R^q H Y ≅ R^q (R ⋙ Ld) Y ≅ Ld (R^q R Y)` (the shape of `closedKeyIso` after its
first step: `rightDerivedPushIso`, `rderIso`, `rderCompExactIso`) has inverse
`bcMorGen R R' Lc Ld (e.inv ≫ κ.inv)` (**`coreInv_eq`**), and `resRDerIso`'s shape is a `bcMorGen`
(**`resCore_eq`**). So every derived piece of `keyIso` is in the C1 `bcMorGen` calculus, where the
σ-squares are `bcMorGen_paste_tr` instances plus sheaf-level cell identities.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact

universe v u v' u' v'' u'' v''' u'''

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {C' : Type u''} [Category.{v''} C'] [Abelian C'] [EnoughInjectives C']
variable {D' : Type u'''} [Category.{v'''} D'] [Abelian D']
variable {R : C ⥤ D} {R' : C' ⥤ D'} [R.Additive] [R'.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteLimits R']
variable (Lc : C ⥤ C') [Lc.Additive] [PreservesFiniteLimits Lc] [PreservesFiniteColimits Lc]
  [Lc.PreservesInjectiveObjects]
variable (Ld : D ⥤ D') [Ld.Additive] [PreservesFiniteLimits Ld] [PreservesFiniteColimits Ld]
variable {H : C ⥤ D'} [H.Additive] (κ : Lc ⋙ R' ≅ H) (e : H ≅ R ⋙ Ld)

/-- **The closed core of `keyIso` is inverse to a base change morphism** (generic). -/
theorem coreInv_eq (q : ℕ) (Y : C) :
    (rderCompExactIso Ld R q Y).inv ≫ (NatTrans.rightDerived e.inv q).app Y ≫
        ((injectiveResolution Y).isoRightDerivedObj H q).hom ≫
        (HomologicalComplex.homologyFunctor _ _ q).map
          ((Functor.mapHomologicalComplexCompIso κ _).inv.app (injectiveResolution Y).cocomplex) ≫
        ((injResMap Lc (injectiveResolution Y)).isoRightDerivedObj R' q).inv =
      bcMorGen R R' Lc Ld (e.inv ≫ κ.inv) q Y := by
  refine Eq.trans ?_ (bcMorGen_ePres Lc Ld (e.symm ≪≫ κ.symm) (injectiveResolution Y) q).symm
  rw [InjectiveResolution.rightDerived_app_eq e.inv (injectiveResolution Y)]
  simp only [rderCompExactIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.app_inv]
  congr 2
  simp only [HomologicalComplex.homologyFunctor_map, ← HomologicalComplex.homologyMap_comp_assoc]
  congr 2
  ext n
  simp
  exact Category.id_comp _

/-- **The shape of `resRDerIso` is a base change morphism** (generic). -/
theorem resCore_eq (α : R ⋙ Ld ≅ Lc ⋙ R') (q : ℕ) (Y : C) :
    (Ld.mapIso ((injectiveResolution Y).isoRightDerivedObj R q) ≪≫
      (EtLeray.homologyMapIso Ld ((R.mapHomologicalComplex _).obj (injectiveResolution Y).cocomplex) q).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ q).mapIso
        ((Functor.mapHomologicalComplexCompIso α _).app (injectiveResolution Y).cocomplex ≪≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (Lc ⋙ R')) _).symm.app
            (injectiveResolution Y).cocomplex) ≪≫
      ((injResMap Lc (injectiveResolution Y)).isoRightDerivedObj R' q).symm).hom =
    bcMorGen R R' Lc Ld α.hom q Y := by
  refine Eq.trans ?_ (bcMorGen_ePres Lc Ld α (injectiveResolution Y) q).symm
  have hX : (Functor.mapHomologicalComplexCompIso α _).hom.app (injectiveResolution Y).cocomplex ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (Lc ⋙ R')) _).inv.app (injectiveResolution Y).cocomplex =
      betaCx R R' Lc Ld α.hom (injectiveResolution Y).cocomplex := by
    ext n
    simp
    exact Category.comp_id _
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Functor.map_comp]
  rw [← Functor.map_comp, hX]
  rfl

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsGenC =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (generic C): the closed core as a definition

`rdpGen Lc κ q Y` is the shape of `rightDerivedPushIso` (EtCompact RDer) with its comparison iso
`κ : Lc ⋙ R' ≅ H` a parameter. `coreGen Lc Ld κ e q Y := rdpGen ≪≫ rderIso ≪≫ rderCompExactIso` is the derived
part of `closedKeyIso` as one definition (its instances keep the instance terms of the caller, so statements
about it have no instance junctions). **`coreGen_inv`** (= **`coreInv_eq'`**): it is inverse to the base change
morphism `bcMorGen R R' Lc Ld (e.hom ≫ κ.inv)` (KsGenA `coreInv_eq` in composite form).
**`sq_transport`**: rewriting two corners of a square (a category-level helper for term-mode instances).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact

universe v u v' u' v'' u'' v''' u''' w₀ w₁ w₂ w₃

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {C' : Type u''} [Category.{v''} C'] [Abelian C'] [EnoughInjectives C']
variable {D' : Type u'''} [Category.{v'''} D'] [Abelian D']
variable {R : C ⥤ D} {R' : C' ⥤ D'} [R.Additive] [R'.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteLimits R']
variable (Lc : C ⥤ C') [Lc.Additive] [PreservesFiniteLimits Lc] [PreservesFiniteColimits Lc]
  [Lc.PreservesInjectiveObjects]
variable (Ld : D ⥤ D') [Ld.Additive] [PreservesFiniteLimits Ld] [PreservesFiniteColimits Ld]
variable {H : C ⥤ D'} [H.Additive] (κ : Lc ⋙ R' ≅ H)

/-- The shape of `rightDerivedPushIso` with the comparison iso `κ` a parameter. -/
def rdpGen (q : ℕ) (Y : C) : (R'.rightDerived q).obj (Lc.obj Y) ≅ (H.rightDerived q).obj Y :=
  (injResMap Lc (injectiveResolution Y)).isoRightDerivedObj R' q ≪≫
    (HomologicalComplex.homologyFunctor _ _ q).mapIso
      ((Functor.mapHomologicalComplexCompIso κ _).app (injectiveResolution Y).cocomplex) ≪≫
    ((injectiveResolution Y).isoRightDerivedObj H q).symm

/-- **The closed core is inverse to a base change morphism** (composite form of `coreInv_eq`). -/
theorem coreInv_eq' (e : R ⋙ Ld ≅ H) (q : ℕ) (Y : C) :
    (rdpGen Lc κ q Y ≪≫ (rderIso e.symm q).app Y ≪≫ rderCompExactIso Ld R q Y).inv =
      bcMorGen R R' Lc Ld (e.hom ≫ κ.inv) q Y := by
  have h := coreInv_eq Lc Ld κ e.symm q Y
  rw [Iso.symm_inv] at h
  rw [← h]
  simp only [rdpGen, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv, Category.assoc]
  rfl

/-- **The derived closed core** `R'^q (Lc Y) ≅ R^q_H Y ≅ R^q_(R ⋙ Ld) Y ≅ Ld (R^q Y)` as one definition. -/
def coreGen (e : R ⋙ Ld ≅ H) (q : ℕ) (Y : C) :
    (R'.rightDerived q).obj (Lc.obj Y) ≅ Ld.obj ((R.rightDerived q).obj Y) :=
  rdpGen Lc κ q Y ≪≫ (rderIso e.symm q).app Y ≪≫ rderCompExactIso Ld R q Y

/-- **The derived closed core is inverse to a base change morphism.** -/
theorem coreGen_inv (e : R ⋙ Ld ≅ H) (q : ℕ) (Y : C) :
    (coreGen Lc Ld κ e q Y).inv = bcMorGen R R' Lc Ld (e.hom ≫ κ.inv) q Y :=
  coreInv_eq' Lc Ld κ e q Y

/-- Rewriting the two inverse corners of a square (for term-mode instances). -/
theorem sq_transport {E : Type w₁} [Category.{w₀} E] {E' : Type w₃} [Category.{w₂} E'] {F : E ⥤ E'}
    {a0 d0 : E} {b c e : E'} {θ : F.obj a0 ⟶ b} {m : b ⟶ c} {x y : c ⟶ e} {u v : a0 ⟶ d0}
    {n : F.obj d0 ⟶ e} (hx : x = y) (hu : u = v) (h : θ ≫ m ≫ y = F.map v ≫ n) :
    θ ≫ m ≫ x = F.map u ≫ n := by
  rw [hx, hu]; exact h

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsClB =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (closed B): the σ-square of `closedKeyIso` (generic in the schemes)

`closedGen` is `closedKeyIso` with all schemes and maps as variables (`closedKeyIso c0 d q F` is
`closedGen .. ((lsh (prodJ c0 d) Λ).obj F)` by definition). **`closedGen_sigma`**: under a map of the data
(`sN, sA, sA', sZ, sP`), `closedGen` commutes with the base change morphisms and the closed cells
(KsClA `core2_sigma_hom` + `core2_natural` + the horizontal pasting `bcCell_pasteH`, glued by the
category-level `sigma_paste`). **`closedGen_natural`** (via `natural_paste`). `phiC` is the comparison
`pi_* ≅ ι_* iP_*` of `closedKeyIso` as a definition with nested target. Every concrete proof is one term-mode
application of a category-level lemma, so the kernel only compares syntactically matching terms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section Paste

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

variable {E : Type u₁} [Category.{v₁} E] {E0 : Type u₂} [Category.{v₂} E0] {C1 : Type u₃} [Category.{v₃} C1]
  {D1 : Type u₄} [Category.{v₄} D1]

/-- Naturality of `R'.map φ ≫ c` from the naturality of `φ` and of `c` (category-level). -/
theorem natural_paste (R' : C1 ⥤ E) (Ld : D1 ⥤ E) {x x' y y' : C1} {t t' : D1} {a : R'.obj x ⟶ Ld.obj t}
    {a' : R'.obj x' ⟶ Ld.obj t'} {φ : x ⟶ y} {φ' : x' ⟶ y'} {c : R'.obj y ⟶ Ld.obj t}
    {c' : R'.obj y' ⟶ Ld.obj t'} {r : t ⟶ t'} {l : y ⟶ y'} {m : x ⟶ x'}
    (ha : a = R'.map φ ≫ c) (ha' : a' = R'.map φ' ≫ c') (hc : c ≫ Ld.map r = R'.map l ≫ c')
    (hφ : m ≫ φ' = φ ≫ l) : a ≫ Ld.map r = R'.map m ≫ a' := by
  subst ha ha'
  rw [Category.assoc, hc, ← Functor.map_comp_assoc, ← hφ, Functor.map_comp_assoc]

/-- The σ-square of `rφ ≫ c` from the σ-square of `c`, a naturality square and the `φ`-cell
(category-level). -/
theorem sigma_paste (F1 : E0 ⥤ E) (Ld₁ : D1 ⥤ E) (R'₁ : C1 ⥤ E) {x0 y0 t0 : E0} {d0 d1 d2 : D1}
    {k0 k1 k2 k3 k4 : C1} {a : x0 ⟶ t0} {rφ : x0 ⟶ y0} {c : y0 ⟶ t0} {z : F1.obj t0 ⟶ Ld₁.obj d0}
    {b : d0 ⟶ d1} {r : d1 ⟶ d2} {b' : F1.obj x0 ⟶ R'₁.obj k0} {pc : k0 ⟶ k1} {φ₁ : k1 ⟶ k2}
    {c₁ : R'₁.obj k2 ⟶ Ld₁.obj d2} {a₁ : R'₁.obj k1 ⟶ Ld₁.obj d2} {b'' : F1.obj y0 ⟶ R'₁.obj k3}
    {cι : k3 ⟶ k4} {c₁' : R'₁.obj k4 ⟶ Ld₁.obj d1} {f2 : k0 ⟶ k3} {l : k4 ⟶ k2}
    (ha : a = rφ ≫ c) (ha₁ : a₁ = R'₁.map φ₁ ≫ c₁)
    (hcore : F1.map c ≫ z ≫ Ld₁.map b = b'' ≫ R'₁.map cι ≫ c₁')
    (hnat : c₁' ≫ Ld₁.map r = R'₁.map l ≫ c₁) (hn : F1.map rφ ≫ b'' = b' ≫ R'₁.map f2)
    (key : f2 ≫ cι ≫ l = pc ≫ φ₁) :
    F1.map a ≫ z ≫ Ld₁.map (b ≫ r) = b' ≫ R'₁.map pc ≫ a₁ := by
  subst ha ha₁
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hcore, hnat, reassoc_of% hn]
  simp only [← Functor.map_comp_assoc, key]

/-- A cell `x ≫ y ≫ θ₁ = F θ ≫ z` with `θ, θ₁` inverted by `φ, φ₁` (category-level). -/
theorem cell_flip (F : E0 ⥤ E) {p p' : E0} {e0 e1 e2 : E} {θ : p ⟶ p'} {φ : p' ⟶ p} {x : F.obj p ⟶ e0}
    {y : e0 ⟶ e1} {θ₁ : e1 ⟶ e2} {φ₁ : e2 ⟶ e1} {z : F.obj p' ⟶ e2}
    (P : x ≫ y ≫ θ₁ = F.map θ ≫ z) (hφθ : φ ≫ θ = 𝟙 p') (hθφ₁ : θ₁ ≫ φ₁ = 𝟙 e1) :
    F.map φ ≫ x ≫ y = z ≫ φ₁ := by
  calc F.map φ ≫ x ≫ y = F.map φ ≫ x ≫ y ≫ θ₁ ≫ φ₁ := by rw [hθφ₁, Category.comp_id]
    _ = F.map φ ≫ F.map θ ≫ z ≫ φ₁ := by rw [reassoc_of% P]
    _ = z ≫ φ₁ := by rw [← F.map_comp_assoc, hφθ, F.map_id, Category.id_comp]

/-- Naturality of `(a.app Y ≪≫ b.app Y).hom` (category-level). -/
theorem phi_nat_gen {F F' : E0 ⥤ E} {K : E0 ⥤ C1} {L : C1 ⥤ E} (a : F ≅ F') (b : F' ≅ K ⋙ L) {X Y : E0}
    (f : X ⟶ Y) : F.map f ≫ (a.app Y ≪≫ b.app Y).hom = (a.app X ≪≫ b.app X).hom ≫ L.map (K.map f) := by
  simp only [Iso.trans_hom, Iso.app_hom, ← Category.assoc, NatTrans.naturality]
  simp only [Category.assoc, NatTrans.naturality, Functor.comp_map]

/-- The inverse of `c ≪≫ d` at `X`, componentwise (category-level; one side). -/
theorem gen_inv {F F' : E0 ⥤ E} {K : E0 ⥤ C1} {L : C1 ⥤ E} (c : K ⋙ L ≅ F') (d : F' ≅ F) (X : E0) :
    (d.symm.app X ≪≫ c.symm.app X).hom ≫ (c ≪≫ d).hom.app X = 𝟙 _ := by simp

/-- The inverse of `c ≪≫ d` at `X`, componentwise (category-level; other side). -/
theorem gen_inv' {F F' : E0 ⥤ E} {K : E0 ⥤ C1} {L : C1 ⥤ E} (c : K ⋙ L ≅ F') (d : F' ≅ F) (X : E0) :
    (c ≪≫ d).hom.app X ≫ (d.symm.app X ≪≫ c.symm.app X).hom = 𝟙 _ := by simp

end Paste

section PreCore

open Abelian

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] [EnoughInjectives C']
variable {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
variable {R : C ⥤ D} {R' : C' ⥤ D'} [R.Additive] [R'.Additive]
variable (Lc : C ⥤ C') [Lc.Additive] [PreservesFiniteLimits Lc] [PreservesFiniteColimits Lc]
  [Lc.PreservesInjectiveObjects]
variable (Ld : D ⥤ D') [Ld.Additive] [PreservesFiniteLimits Ld] [PreservesFiniteColimits Ld]
variable {H : C ⥤ D'} [H.Additive] (κ : Lc ⋙ R' ≅ H)

/-- The core `coreGen` precomposed with `R'^q` of an iso into `Lc Y` (the shape of `closedKeyIso`). -/
def preCore (e : R ⋙ Ld ≅ H) (q : ℕ) {X : C'} (Y : C) (φ : X ≅ Lc.obj Y) :
    (R'.rightDerived q).obj X ≅ Ld.obj ((R.rightDerived q).obj Y) :=
  (R'.rightDerived q).mapIso φ ≪≫ coreGen Lc Ld κ e q Y

theorem preCore_hom (e : R ⋙ Ld ≅ H) (q : ℕ) {X : C'} (Y : C) (φ : X ≅ Lc.obj Y) :
    (preCore Lc Ld κ e q Y φ).hom = (R'.rightDerived q).map φ.hom ≫ (coreGen Lc Ld κ e q Y).hom :=
  rfl

end PreCore

section Gen

variable {Nn A A' Z P : Scheme.{u}} (iP : Nn ⟶ A) (ι : A ⟶ A') [IsClosedImmersion ι] (pi : Nn ⟶ A')
  (hc : iP ≫ ι = pi) (g' : A' ⟶ P) (g : A ⟶ Z) (i : Z ⟶ P) [IsClosedImmersion i] (w : ι ≫ g' = g ≫ i)

/-- The comparison `pi_* N0 ≅ ι_* (iP_* N0)` inside `closedKeyIso` (nested target, no nested proofs). -/
def phiC (N0 : EtSh Λ Nn) : (push pi Λ).obj N0 ≅ (push ι Λ).obj ((push iP Λ).obj N0) :=
  (pushCongr (Λ := Λ) hc).symm.app N0 ≪≫ (pushCompIso Λ iP ι).symm.app N0

/-- `phiC` is natural. -/
theorem phiC_natural {N0 N0' : EtSh Λ Nn} (f : N0 ⟶ N0') :
    (push pi Λ).map f ≫ (phiC iP ι pi hc N0').hom = (phiC iP ι pi hc N0).hom ≫ (push ι Λ).map ((push iP Λ).map f) :=
  phi_nat_gen (pushCongr (Λ := Λ) hc).symm (pushCompIso Λ iP ι).symm f

/-- `pushCompIso'` unfolded with a chosen proof (`rfl`: compares at the regular head `pushCongr`). -/
theorem pc'_eq (e : pi = iP ≫ ι) :
    pushCompIso' Λ iP ι pi e = pushCompIso Λ iP ι ≪≫ pushCongr (Λ := Λ) hc :=
  rfl

/-- `phiC` inverts `pushCompIso'` (one side). -/
theorem phiC_pc' (N0 : EtSh Λ Nn) :
    (phiC iP ι pi hc N0).hom ≫ (pushCompIso' Λ iP ι pi hc.symm).hom.app N0 = 𝟙 _ := by
  rw [pc'_eq iP ι pi hc]
  exact gen_inv _ _ N0

/-- `phiC` inverts `pushCompIso'` (other side). -/
theorem pc'_phiC (N0 : EtSh Λ Nn) :
    (pushCompIso' Λ iP ι pi hc.symm).hom.app N0 ≫ (phiC iP ι pi hc N0).hom = 𝟙 _ := by
  rw [pc'_eq iP ι pi hc]
  exact gen_inv' _ _ N0

end Gen

section Sigma

end Sigma

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsBrA =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (closed bridge, step A): `closedKeyIso` as a `keyShape`

**`keyShape`** (any abelian categories): the composite `R'^q φ ≪≫ ρ ≪≫ (rderIso e⁻¹).app Y ≪≫ rderCompExactIso`,
with each `HasInjectiveResolutions` proof a binder (so concrete instances are compared at the regular head
`keyShape`, by proof irrelevance). **`closedKeyIso_eqT`**: `closedKeyIso c0 d q F` (EtLeray Key) is a `keyShape`
(`rfl`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

section Shape

open Abelian

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']

/-- The shape of `closedKeyIso`: `R'^q φ ≪≫ ρ ≪≫ (rderIso e⁻¹).app Y ≪≫ rderCompExactIso Ld R q Y`. -/
def keyShape {hC : HasInjectiveResolutions C} {hC' : HasInjectiveResolutions C'}
    {hC₁ : HasInjectiveResolutions C} {hC₁' : HasInjectiveResolutions C'}
    {R : C ⥤ D} {R' : C' ⥤ D'} [R.Additive] [R'.Additive] (Lc : C ⥤ C') (Ld : D ⥤ D') [Ld.Additive]
    [Ld.PreservesHomology] {H : C ⥤ D'} [H.Additive] (q : ℕ) {X : C'} (Y : C) (φ : X ≅ Lc.obj Y)
    (ρ : (@Functor.rightDerived C' _ D' _ _ hC₁' _ R' _ q).obj (Lc.obj Y) ≅
      (@Functor.rightDerived C _ D' _ _ hC₁ _ H _ q).obj Y) (e : R ⋙ Ld ≅ H) :
    (@Functor.rightDerived C' _ D' _ _ hC' _ R' _ q).obj X ≅
      Ld.obj ((@Functor.rightDerived C _ D _ _ hC _ R _ q).obj Y) :=
  (@Functor.rightDerived C' _ D' _ _ hC' _ R' _ q).mapIso φ ≪≫ ρ ≪≫
    (@rderIso C D' _ _ _ _ hC _ _ _ _ e.symm q).app Y ≪≫ @rderCompExactIso D D' _ _ _ _ Ld _ _ C _ _ R _ hC q Y

end Shape

universe u

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsBrC =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (closed bridge, step C): `closedKeyIso` is `closedGen`

**`keyShape_eq`** (any abelian categories): KsBrA's `keyShape` is KsClB's `preCore` once its derived factor `ρ` is
`rdpGen`. **`closedKeyIso_eq`**: `closedKeyIso c0 d q F` (EtLeray Key) is KsClB `closedGen` at the data of `c0, d`
(one term from KsBrA `closedKeyIso_eqT`, KsRdp `rdp_eq` and `keyShape_eq`), so the σ-square `closedGen_sigma`
applies to it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

section ShapeEq

open Abelian

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] [EnoughInjectives C']
variable {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
variable {R : C ⥤ D} {R' : C' ⥤ D'} [R.Additive] [R'.Additive]
variable (Lc : C ⥤ C') [Lc.Additive] [PreservesFiniteLimits Lc] [PreservesFiniteColimits Lc]
  [Lc.PreservesInjectiveObjects]
variable (Ld : D ⥤ D') [Ld.Additive] [PreservesFiniteLimits Ld] [PreservesFiniteColimits Ld]
variable {H : C ⥤ D'} [H.Additive] (κ : Lc ⋙ R' ≅ H)

/-- **`keyShape` is `preCore`** once its derived factor is `rdpGen`. -/
theorem keyShape_eq {hC : HasInjectiveResolutions C} {hC' : HasInjectiveResolutions C'}
    {hC₁ : HasInjectiveResolutions C} {hC₁' : HasInjectiveResolutions C'} (e : R ⋙ Ld ≅ H)
    (q : ℕ) {X : C'} (Y : C) (φ : X ≅ Lc.obj Y)
    (ρ : (@Functor.rightDerived C' _ D' _ _ hC₁' _ R' _ q).obj (Lc.obj Y) ≅
      (@Functor.rightDerived C _ D' _ _ hC₁ _ H _ q).obj Y) (hρ : ρ = rdpGen Lc κ q Y) :
    keyShape (hC := hC) (hC' := hC') Lc Ld q Y φ ρ e = preCore Lc Ld κ e q Y φ := by
  subst hρ
  rfl

end ShapeEq

universe u

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_TrJ =====
section

/-!
# The lsh half of `extTr` is the extension-by-zero base change cell

`trJ d : j₁_! ⋙ eZ^* ≅ eX^* ⋙ j₂_!` (the lsh part of `extTr d`), `extTr = trI + i₂_*(trJ)`, and
`trJ.inv = lshCell` of the square `d.hj`, via conjugates: `conj (trJ.inv)` is a chain of `pull`/`push` isos,
which is the base change cell `bcCell` by a section computation (generic in the scheme isomorphisms).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

section Gen

variable {X₁ Z₁ X₂ Z₂ : Scheme.{u}} (j1 : X₁ ⟶ Z₁) (j2 : X₂ ⟶ Z₂) (fX : X₁ ≅ X₂) (fZ : Z₁ ≅ Z₂)
  (hj : j1 ≫ fZ.hom = fX.hom ≫ j2) (w : fX.inv ≫ j1 = j2 ≫ fZ.inv)

/-- `map_left_fst_r` with the codomain of `m` in composite form and the projection in nested form. -/
theorem map_left_fst_rc {X Y B C : Scheme.{u}} (f : X ⟶ Y) (b : Y ⟶ B) (a : B ⟶ C) {V' : Y.Etale}
    {T : C.Etale} (m : V' ⟶ (etPull a ⋙ etPull b).obj T) {W : Scheme.{u}}
    (k : ((etPull b).obj ((etPull a).obj T)).left ⟶ W) :
    ((etPull f).map m).left ≫ pullback.fst ((etPull b).obj ((etPull a).obj T)).hom f ≫ k =
      pullback.fst V'.hom f ≫ m.left ≫ k :=
  map_left_fst_r f m k

/-- The site identity behind `trJK_gen`. -/
theorem trJ_site (V : Z₁.Etale) :
    (etPull fX.inv).map ((((etPull j1).map (unSite fZ V) ≫
        (etPullCompIso j1 fZ.hom).inv.app ((etPull fZ.inv).obj V)) ≫ etPullCongr hj ((etPull fZ.inv).obj V)) ≫
        (etPullCompIso fX.hom j2).hom.app ((etPull fZ.inv).obj V)) ≫
      coSite fX ((etPull j2).obj ((etPull fZ.inv).obj V)) =
    bcSite j2 j1 fZ.inv fX.inv w V := by
  refine etPull2_ext_r j2 fZ.inv ?_
  rw [bcSite_fst_r j2 j1 fZ.inv fX.inv w V (𝟙 _)]
  simp only [etLeft_comp, Category.assoc, coSite_left_r, map_left_fst_rc,
    etPullCompIso_hom_fst_fst_r, etPullCongr_left_fst_r, etPullCompIso_inv_fst_r, unSite_fst_fst_r]

/-- Sections of a right whiskering by `pull f` (generic in the natural transformation). -/
theorem whiskerRight_pull_pbSec {Z Y X : Scheme.{u}} (f : X ⟶ Y) {P Q : EtSh Λ Z ⥤ EtSh Λ Y} (α : P ⟶ Q)
    (G : EtSh Λ Z) {V : Y.Etale} (x : (P.obj G).obj.obj (op V)) :
    (((Functor.whiskerRight α (pull f Λ)).app G).hom.app (op ((etPull f).obj V))).hom (pbSec f x) =
      pbSec f (((α.app G).hom.app (op V)).hom x) := by
  rw [Functor.whiskerRight_app]
  exact (pbSec_natural f (α.app G) x).symm

/-- Sections of a left whiskering (generic in the natural transformation). -/
theorem whiskerLeft_sec {A B C : Scheme.{u}} (P : EtSh Λ A ⥤ EtSh Λ B) {P' Q' : EtSh Λ B ⥤ EtSh Λ C}
    (β : P' ⟶ Q') (G : EtSh Λ A) (U : C.Etaleᵒᵖ) (s : ((P ⋙ P').obj G).obj.obj U) :
    (((Functor.whiskerLeft P β).app G).hom.app U).hom s = ((β.app (P.obj G)).hom.app U).hom s := rfl

/-- **The section computation behind `trJK_gen`**, generic in the five components and the target `B`
(the component types are exactly those of `NatTrans.comp_app` applied to the chain). -/
theorem trJ_gen_app (G : EtSh Λ Z₂)
    (C1 : (push fZ.inv Λ ⋙ pull j1 Λ).obj G ⟶ (pull fZ.hom Λ ⋙ pull j1 Λ).obj G)
    (hC1 : ∀ (V : Z₁.Etale) (x : ((push fZ.inv Λ).obj G).obj.obj (op V)),
      (C1.hom.app (op ((etPull j1).obj V))).hom (pbSec j1 x) =
        ((((pull j1 Λ).obj ((pull fZ.hom Λ).obj G)).obj.map ((etPull j1).map (unSite fZ V)).op).hom
          (pbSec j1 (pbSec fZ.hom (F := G) (V := (etPull fZ.inv).obj V) x))))
    (C2 : (pull fZ.hom Λ ⋙ pull j1 Λ).obj G ⟶ (pull (j1 ≫ fZ.hom) Λ).obj G)
    (hC2 : ∀ (T : Z₂.Etale) (Z : X₁.Etale) (a : Z ⟶ (etPull j1).obj ((etPull fZ.hom).obj T))
      (x : G.obj.obj (op T)),
      (C2.hom.app (op Z)).hom ((((pull j1 Λ).obj ((pull fZ.hom Λ).obj G)).obj.map a.op).hom
          (pbSec j1 (pbSec fZ.hom x))) =
        ((((pull (j1 ≫ fZ.hom) Λ).obj G).obj.map (a ≫ (etPullCompIso j1 fZ.hom).inv.app T).op).hom
          (pbSec (j1 ≫ fZ.hom) x)))
    (C3 : (pull (j1 ≫ fZ.hom) Λ).obj G ⟶ (pull (fX.hom ≫ j2) Λ).obj G)
    (hC3 : ∀ (T : Z₂.Etale) (Z : X₁.Etale) (a : Z ⟶ (etPull (j1 ≫ fZ.hom)).obj T) (x : G.obj.obj (op T)),
      (C3.hom.app (op Z)).hom ((((pull (j1 ≫ fZ.hom) Λ).obj G).obj.map a.op).hom (pbSec (j1 ≫ fZ.hom) x)) =
        ((((pull (fX.hom ≫ j2) Λ).obj G).obj.map (a ≫ etPullCongr hj T).op).hom (pbSec (fX.hom ≫ j2) x)))
    (C4 : (pull (fX.hom ≫ j2) Λ).obj G ⟶ (pull j2 Λ ⋙ pull fX.hom Λ).obj G)
    (hC4 : ∀ (T : Z₂.Etale) (Z : X₁.Etale) (a : Z ⟶ (etPull (fX.hom ≫ j2)).obj T) (x : G.obj.obj (op T)),
      (C4.hom.app (op Z)).hom ((((pull (fX.hom ≫ j2) Λ).obj G).obj.map a.op).hom (pbSec (fX.hom ≫ j2) x)) =
        ((((pull fX.hom Λ).obj ((pull j2 Λ).obj G)).obj.map (a ≫ (etPullCompIso fX.hom j2).hom.app T).op).hom
          (pbSec fX.hom (pbSec j2 x))))
    (C5 : (pull j2 Λ ⋙ pull fX.hom Λ).obj G ⟶ (pull j2 Λ ⋙ push fX.inv Λ).obj G)
    (hC5 : ∀ (T' : X₂.Etale) (Z : X₁.Etale) (a : Z ⟶ (etPull fX.hom).obj T')
      (y : ((pull j2 Λ).obj G).obj.obj (op T')),
      (C5.hom.app (op Z)).hom ((((pull fX.hom Λ).obj ((pull j2 Λ).obj G)).obj.map a.op).hom (pbSec fX.hom y)) =
        (((pull j2 Λ).obj G).obj.map ((etPull fX.inv).map a ≫ coSite fX T').op).hom y)
    (B : (push fZ.inv Λ ⋙ pull j1 Λ).obj G ⟶ (pull j2 Λ ⋙ push fX.inv Λ).obj G)
    (hB : B = (bcCell Λ j2 j1 fZ.inv fX.inv w).app G) :
    C1 ≫ C2 ≫ C3 ≫ C4 ≫ C5 = B := by
  refine pull_hom_ext j1 (fun V x => ?_)
  refine Eq.trans ?_ (bcCell_pbSecN j2 j1 fZ.inv fX.inv w G B hB x).symm
  refine (sh_comp_apply_of C1 _ _ _ _ (hC1 V x)).trans ?_
  refine (sh_comp_apply_of C2 _ _ _ _ (hC2 _ _ _ x)).trans ?_
  refine (sh_comp_apply_of C3 _ _ _ _ (hC3 _ _ _ x)).trans ?_
  refine (sh_comp_apply_of C4 _ _ _ _ (hC4 _ _ _ x)).trans ?_
  refine (hC5 _ _ _ _).trans ?_
  exact map_congr_apply _ (congrArg Quiver.Hom.op (trJ_site j1 j2 fX fZ hj w V)) _

theorem trJ_hC1 (G : EtSh Λ Z₂) (V : Z₁.Etale) (x : ((push fZ.inv Λ).obj G).obj.obj (op V)) :
    (((Functor.whiskerRight (pullIsoPushInv Λ fZ).inv (pull j1 Λ)).app G).hom.app
        (op ((etPull j1).obj V))).hom (pbSec j1 x) =
      ((((pull j1 Λ).obj ((pull fZ.hom Λ).obj G)).obj.map ((etPull j1).map (unSite fZ V)).op).hom
        (pbSec j1 (pbSec fZ.hom (F := G) (V := (etPull fZ.inv).obj V) x))) := by
  rw [whiskerRight_pull_pbSec, pullIsoPushInv_inv_sec, pbSec_restrict]

theorem trJ_hC3 (G : EtSh Λ Z₂) (T : Z₂.Etale) (Z : X₁.Etale) (a : Z ⟶ (etPull (j1 ≫ fZ.hom)).obj T)
    (x : G.obj.obj (op T)) :
    (((pullCongr Λ hj).hom.app G).hom.app (op Z)).hom
        ((((pull (j1 ≫ fZ.hom) Λ).obj G).obj.map a.op).hom (pbSec (j1 ≫ fZ.hom) x)) =
      ((((pull (fX.hom ≫ j2) Λ).obj G).obj.map (a ≫ etPullCongr hj T).op).hom (pbSec (fX.hom ≫ j2) x)) := by
  rw [pullCongr_pbSecO, ← op_comp]

theorem trJ_hC5 (G : EtSh Λ Z₂) (T' : X₂.Etale) (Z : X₁.Etale) (a : Z ⟶ (etPull fX.hom).obj T')
    (y : ((pull j2 Λ).obj G).obj.obj (op T')) :
    (((Functor.whiskerLeft (pull j2 Λ) (pullIsoPushInv Λ fX).hom).app G).hom.app (op Z)).hom
        ((((pull fX.hom Λ).obj ((pull j2 Λ).obj G)).obj.map a.op).hom (pbSec fX.hom y)) =
      (((pull j2 Λ).obj G).obj.map ((etPull fX.inv).map a ≫ coSite fX T').op).hom y := by
  rw [whiskerLeft_sec, nat_apply, pullIsoPushInv_hom_pbSec, push_obj_map_sec, ← mapO_comp_apply, ← op_comp]

end Gen

section TrJ

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

variable (Λ) in
/-- **The lsh half of `extTr d`**: `j₁_! ⋙ eZ^* ≅ j₁_! ⋙ (eZ⁻¹)_* ≅ (j₁ ≫ eZ⁻¹)_! ≅ (eX⁻¹ ≫ j₂)_! ≅ eX^* ⋙ j₂_!`. -/
def trJ : lsh c₁.j Λ ⋙ pull d.eZ.hom Λ ≅ pull d.eX.hom Λ ⋙ lsh c₂.j Λ :=
  Functor.isoWhiskerLeft (lsh c₁.j Λ) (pullIsoPushInv Λ d.eZ) ≪≫
    Functor.isoWhiskerLeft (lsh c₁.j Λ) (lshIsoPush Λ d.eZ.symm).symm ≪≫
    (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) c₁.j d.eZ.inv).symm ≪≫
    RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) d.hj' ≪≫
    RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) d.eX.inv c₂.j ≪≫
    Functor.isoWhiskerRight (lshIsoPush Λ d.eX.symm ≪≫ (pullIsoPushInv Λ d.eX).symm) (lsh c₂.j Λ)

/-- Cancelling `G(e⁻¹) ≫ G(e)` in front of a composite (generic). -/
theorem map_inv_hom_app_assoc {C D E : Type*} [Category C] [Category D] [Category E] {P Q : C ⥤ D}
    (e : P ≅ Q) (G : D ⥤ E) (X : C) {Y : E} (h : G.obj (Q.obj X) ⟶ Y) :
    G.map (e.inv.app X) ≫ G.map (e.hom.app X) ≫ h = h := by
  rw [← G.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Generic form of `extTr_hom_app`: all component isomorphisms abstract, the three isomorphisms given
by their defining equations. -/
theorem extTr_app_gen (F : EtSh Λ X₁)
    (I1 : pull d.eP.hom Λ ≅ push d.eP.inv Λ)
    (I2 : push c₁.i Λ ⋙ push d.eP.inv Λ ≅ push (c₁.i ≫ d.eP.inv) Λ)
    (I3 : push (c₁.i ≫ d.eP.inv) Λ ≅ push (d.eZ.inv ≫ c₂.i) Λ)
    (I4 : push d.eZ.inv Λ ⋙ push c₂.i Λ ≅ push (d.eZ.inv ≫ c₂.i) Λ)
    (I6 : pull d.eZ.hom Λ ≅ push d.eZ.inv Λ)
    (K : lsh c₁.j Λ ⋙ push d.eZ.symm.hom Λ ≅ pull d.eX.hom Λ ⋙ lsh c₂.j Λ)
    (E : c₁.ext Λ ⋙ pull d.eP.hom Λ ≅ pull d.eX.hom Λ ⋙ c₂.ext Λ)
    (hE : E = Functor.isoWhiskerLeft (c₁.ext Λ) I1 ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (lsh c₁.j Λ) (I2 ≪≫ I3 ≪≫ I4.symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight K (push c₂.i Λ) ≪≫ Functor.associator _ _ _)
    (T : push c₁.i Λ ⋙ pull d.eP.hom Λ ≅ pull d.eZ.hom Λ ⋙ push c₂.i Λ)
    (hT : T = Functor.isoWhiskerLeft (push c₁.i Λ) I1 ≪≫ I2 ≪≫ I3 ≪≫ I4.symm ≪≫
      Functor.isoWhiskerRight I6.symm (push c₂.i Λ))
    (J : lsh c₁.j Λ ⋙ pull d.eZ.hom Λ ≅ pull d.eX.hom Λ ⋙ lsh c₂.j Λ)
    (hJ : J = Functor.isoWhiskerLeft (lsh c₁.j Λ) I6 ≪≫ K) :
    E.hom.app F = T.hom.app ((lsh c₁.j Λ).obj F) ≫ (push c₂.i Λ).map (J.hom.app F) := by
  subst hE hT hJ
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc,
    CategoryTheory.Functor.map_comp]
  rw [map_inv_hom_app_assoc]
  rfl

/-- **`extTr = trI ∘ i₂_*(trJ)` at an object.** -/
theorem extTr_hom_app (F : EtSh Λ X₁) :
    (extTr d Λ).hom.app F =
      (trI Λ d).hom.app ((lsh c₁.j Λ).obj F) ≫ (push c₂.i Λ).map ((trJ Λ d).hom.app F) :=
  extTr_app_gen d F (pullIsoPushInv Λ d.eP) (pushCompIso Λ c₁.i d.eP.inv)
    (RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) d.hi') (pushCompIso Λ d.eZ.inv c₂.i) (pullIsoPushInv Λ d.eZ)
    (Functor.isoWhiskerLeft (lsh c₁.j Λ) (lshIsoPush Λ d.eZ.symm).symm ≪≫
      (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) c₁.j d.eZ.inv).symm ≪≫
      RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) d.hj' ≪≫
      RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) d.eX.inv c₂.j ≪≫
      Functor.isoWhiskerRight (lshIsoPush Λ d.eX.symm ≪≫ (pullIsoPushInv Λ d.eX).symm) (lsh c₂.j Λ))
    (extTr d Λ) rfl (trI Λ d) rfl (trJ Λ d) rfl

theorem trJ_inv_expand : (trJ Λ d).inv =
    Functor.whiskerRight (pullIsoPushInv Λ d.eX).hom (lsh c₂.j Λ) ≫
      Functor.whiskerRight (lshIsoPush Λ d.eX.symm).inv (lsh c₂.j Λ) ≫
      (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) d.eX.inv c₂.j).inv ≫
      (RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) d.hj').inv ≫
      (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) c₁.j d.eZ.inv).hom ≫
      Functor.whiskerLeft (lsh c₁.j Λ) (lshIsoPush Λ d.eZ.symm).hom ≫
      Functor.whiskerLeft (lsh c₁.j Λ) (pullIsoPushInv Λ d.eZ).inv := by
  simp only [trJ, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_comp, Category.assoc]

end TrJ

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PIdA =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step C-d): `pullIdIso` on sections

* `pushId_inv_sec`: `(pushId Λ X).inv` on sections is restriction along `(etPullIdC U).hom`.
* `pullIdIso_hom_pbSec`: `(pullIdIso Λ X).hom.app F` sends `pbSec (𝟙 X) x` to the restriction of `x` along
  `(etPullIdC V).hom` (from `Adjunction.unit_leftAdjointUniq_hom_app`). With `pull_hom_ext` this determines
  `(pullIdIso Λ X).hom.app F`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

/-- `(pushId Λ X).inv` on sections: restriction along `(etPullIdC U).hom`. -/
theorem pushId_inv_sec (X : Scheme.{u}) (Q : EtSh Λ X) (U : X.Etale) (s : Q.obj.obj (op U)) :
    (((pushId Λ X).inv.app Q).hom.app (op U)).hom s = (Q.obj.map (etPullIdC U).hom.op).hom s := by
  have h := pushId_hom_sec X Q U ((((pushId Λ X).inv.app Q).hom.app (op U)).hom s)
  rw [← sh_comp_apply_of ((pushId Λ X).inv.app Q) ((pushId Λ X).hom.app Q) (op U) s _ rfl,
    Iso.inv_hom_id_app] at h
  have h' : (Q.obj.map (etPullIdC U).inv.op).hom ((((pushId Λ X).inv.app Q).hom.app (op U)).hom s) = s :=
    h.symm
  calc (((pushId Λ X).inv.app Q).hom.app (op U)).hom s
      = (Q.obj.map ((etPullIdC U).hom ≫ (etPullIdC U).inv).op).hom
          ((((pushId Λ X).inv.app Q).hom.app (op U)).hom s) := by
        rw [Iso.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
        rfl
    _ = (Q.obj.map (etPullIdC U).hom.op).hom ((Q.obj.map (etPullIdC U).inv.op).hom
          ((((pushId Λ X).inv.app Q).hom.app (op U)).hom s)) := (mapMapApply _ _ _).symm
    _ = (Q.obj.map (etPullIdC U).hom.op).hom s := by rw [h']

/-- The unit of `Adjunction.id.ofNatIsoRight (pushId Λ X).symm` is `(pushId Λ X).inv`. -/
theorem pushIdAdj_unit_app (X : Scheme.{u}) (F : EtSh Λ X) :
    (Adjunction.id.ofNatIsoRight (pushId Λ X).symm).unit.app F = (pushId Λ X).inv.app F := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]
  simp

/-- **`pullIdIso` on pulled-back sections.** -/
theorem pullIdIso_hom_pbSec (X : Scheme.{u}) (F : EtSh Λ X) (V : X.Etale) (x : F.obj.obj (op V)) :
    ((((pullIdIso Λ X).hom.app F).hom.app (op ((etPull (𝟙 X)).obj V))).hom (pbSec (𝟙 X) x)) =
      (F.obj.map (etPullIdC V).hom.op).hom x := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app (pullAdj (𝟙 X) Λ)
    (Adjunction.id.ofNatIsoRight (pushId Λ X).symm) F
  rw [pushIdAdj_unit_app] at h1
  have h2 := congrArg (fun φ => (φ.hom.app (op V)).hom x) h1
  have h3 := sh_comp_apply_of ((pullAdj (𝟙 X) Λ).unit.app F)
    ((push (𝟙 X) Λ).map
      (((pullAdj (𝟙 X) Λ).leftAdjointUniq (Adjunction.id.ofNatIsoRight (pushId Λ X).symm)).hom.app F))
    (op V) x _ (unit_pbSec (𝟙 X) F V x)
  exact (push_map_sec (𝟙 X) _ V (pbSec (𝟙 X) x)).symm.trans
    (h3.symm.trans (h2.trans (pushId_inv_sec X F V x)))

section Unitors

/-- Naturality of a sheaf map on sections (local copy of `C1.nat_apply`, avoiding its import). -/
theorem pidNat_apply {Z : Scheme.{u}} {F G : EtSh Λ Z} (τ : F ⟶ G) {U U' : Z.Etaleᵒᵖ} (f : U ⟶ U')
    (x : F.obj.obj U) : (τ.hom.app U').hom ((F.obj.map f).hom x) = (G.obj.map f).hom ((τ.hom.app U).hom x) :=
  congrArg (fun m => m.hom x) (τ.hom.naturality f)

variable {W' W : Scheme.{u}} (e : W' ⟶ W)

/-- Site identity for the left unitor: `etPullCompHom' (𝟙) e e ≫ etPullIdC.hom = 𝟙`. -/
theorem etPullCompHom'_id_left (V : W.Etale) :
    etPullCompHom' (𝟙 W') e e (Category.id_comp e).symm V ≫ (etPullIdC ((etPull e).obj V)).hom =
      𝟙 ((etPull e).obj V) := by
  refine etPull1_ext_r e ?_
  simp only [etLeft_comp, etLeft_id, Category.id_comp, Category.assoc, etPullIdC_hom_left,
    etPullCompHom'_fst_r]

/-- Site identity for the right unitor: `etPullCompHom' e (𝟙) e ≫ e^*(etPullIdC.hom) = 𝟙`. -/
theorem etPullCompHom'_id_right (V : W.Etale) :
    etPullCompHom' e (𝟙 W) e (Category.comp_id e).symm V ≫ (etPull e).map (etPullIdC V).hom =
      𝟙 ((etPull e).obj V) := by
  refine etPull1_ext_r e ?_
  simp only [etLeft_comp, etLeft_id, Category.id_comp, Category.assoc, etPull_map_left_fst_r,
    etPullIdC_hom_left, etPullCompHom'_fst_r]

/-- **Left unitor coherence**: `(𝟙 ≫ e)^* ≅ e^* 𝟙^*` followed by `pullIdIso` is the identity. -/
theorem pullIdIso_left (F : EtSh Λ W) :
    (pullCompIso' Λ (𝟙 W') e e (Category.id_comp e).symm).hom.app F ≫
      (pullIdIso Λ W').hom.app ((pull e Λ).obj F) = 𝟙 _ := by
  refine pull_hom_ext e (fun V x => ?_)
  rw [sh_comp_apply_of _ _ _ (pbSec e x) _ (pullCompIso'_pbSecN (𝟙 W') e e _ _ rfl x), pidNat_apply,
    pullIdIso_hom_pbSec]
  dsimp only [Functor.id_obj]
  rw [mapMapApply, etPullCompHom'_id_left, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **Right unitor coherence**: `(e ≫ 𝟙)^* ≅ 𝟙^*`-then-`e^*` followed by `e^*(pullIdIso)` is the identity. -/
theorem pullIdIso_right (F : EtSh Λ W) :
    (pullCompIso' Λ e (𝟙 W) e (Category.comp_id e).symm).hom.app F ≫
      (pull e Λ).map ((pullIdIso Λ W).hom.app F) = 𝟙 _ := by
  refine pull_hom_ext e (fun V x => ?_)
  rw [sh_comp_apply_of _ _ _ (pbSec e x) _ (pullCompIso'_pbSecN e (𝟙 W) e _ _ rfl x), pullMap_pbSec,
    pullIdIso_hom_pbSec]
  dsimp only [Functor.id_obj]
  rw [pbSec_restrict, mapMapApply, etPullCompHom'_id_right, op_id, CategoryTheory.Functor.map_id]
  rfl

end Unitors

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_CptSig =====
section

/-!
# S4-EtArith-A, part 3 (row SIGMA): `σ` on the lib's compactifications

* generic: `cptIso_hfX` (a `CptIso` intertwines the structure maps), `cptIso_hZ`, `pbIso` (isomorphism of
  pullbacks from isomorphisms of cospans), `cptIsoProd` (products of `CptIso`s over a common base iso) and
  `cptIsoBC` (base change of a `CptIso` along an iso of the new bases);
* `A1.cptSig τ : CptIso (A1.cpt K) (A1.cpt K)` (`σ_{A^1}`, `σ_{P^1}`, `σ_K`);
* the tower: `AnSig τ n` (a `CptIso (An.cpt K n) (An.cpt K n)` with base `σ_K`), **`sigAn τ n : A^n ≅ A^n`**,
  `sigAn_toSpecK`, `sigAn_succ_hom`; `An.projSig τ n : CptIso (An.projCpt K n) (An.projCpt K n)` with
  `An.projSig_eX : (An.projSig τ n).eX = sigAn τ (n + 1)`; `A1.cptOverSig` for `A1.cptOver K g`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1

universe u

section Gen

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}

/-- A `CptIso` intertwines the structure maps. -/
theorem cptIso_hfX (d : CptIso c₂ c₁) : f₂ ≫ d.eB.hom = d.eX.hom ≫ f₁ :=
  calc f₂ ≫ d.eB.hom = (c₂.j ≫ c₂.i ≫ c₂.fbar) ≫ d.eB.hom := by rw [c₂.comm]
    _ = d.eX.hom ≫ (c₁.j ≫ c₁.i ≫ c₁.fbar) := by
      simp only [Category.assoc, d.hf, reassoc_of% d.hi, reassoc_of% d.hj]
    _ = d.eX.hom ≫ f₁ := by rw [c₁.comm]

/-- A `CptIso` intertwines the maps from the closures. -/
theorem cptIso_hZ (d : CptIso c₂ c₁) : (c₂.i ≫ c₂.fbar) ≫ d.eB.hom = d.eZ.hom ≫ c₁.i ≫ c₁.fbar := by
  simp only [Category.assoc, d.hf, reassoc_of% d.hi]

end Gen

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism of pullbacks induced by isomorphisms of cospans. -/
def pbIso {Xa Ya Sa Xb Yb Sb : Scheme.{u}} {fa : Xa ⟶ Sa} {ga : Ya ⟶ Sa} {fb : Xb ⟶ Sb}
    {gb : Yb ⟶ Sb} (eX : Xa ≅ Xb) (eY : Ya ≅ Yb) (eS : Sa ≅ Sb) (hf : fa ≫ eS.hom = eX.hom ≫ fb)
    (hg : ga ≫ eS.hom = eY.hom ≫ gb) : pullback fa ga ≅ pullback fb gb where
  hom := pullback.map fa ga fb gb eX.hom eY.hom eS.hom hf hg
  inv := pullback.map fb gb fa ga eX.inv eY.inv eS.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc])
    (by rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc])
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

theorem pbIso_hom {Xa Ya Sa Xb Yb Sb : Scheme.{u}} {fa : Xa ⟶ Sa} {ga : Ya ⟶ Sa} {fb : Xb ⟶ Sb}
    {gb : Yb ⟶ Sb} (eX : Xa ≅ Xb) (eY : Ya ≅ Yb) (eS : Sa ≅ Sb) (hf : fa ≫ eS.hom = eX.hom ≫ fb)
    (hg : ga ≫ eS.hom = eY.hom ≫ gb) :
    (pbIso eX eY eS hf hg).hom = pullback.map fa ga fb gb eX.hom eY.hom eS.hom hf hg := rfl

section Prod

variable {X B X' B' X₂ X₂' : Scheme.{u}} {f : X ⟶ B} {f' : X' ⟶ B'} {f₂ : X₂ ⟶ B} {f₂' : X₂' ⟶ B'}
  {c : Cpt f} {c' : Cpt f'} {c₂ : Cpt f₂} {c₂' : Cpt f₂'}

set_option backward.isDefEq.respectTransparency false in
/-- **Products of `CptIso`s** over a common base isomorphism. -/
def cptIsoProd (d : CptIso c c') (d₂ : CptIso c₂ c₂') (hB : d.eB = d₂.eB) :
    CptIso (c.prod c₂) (c'.prod c₂') where
  eX := pbIso d.eX d₂.eX d₂.eB (by rw [← hB]; exact cptIso_hfX d) (cptIso_hfX d₂)
  eB := d₂.eB
  eZ := pbIso d.eZ d₂.eZ d₂.eB (by rw [← hB]; exact cptIso_hZ d) (cptIso_hZ d₂)
  eP := pbIso d.eP d₂.eP d₂.eB (by rw [← hB]; exact d.hf) d₂.hf
  hj := by
    dsimp only [Cpt.prod]
    ext <;> simp [pbIso_hom, d.hj, d₂.hj]
  hi := by
    dsimp only [Cpt.prod]
    ext <;> simp [pbIso_hom, d.hi, d₂.hi]
  hf := by
    dsimp only [Cpt.prod]
    simp [pbIso_hom, d₂.hf]

theorem cptIsoProd_eB (d : CptIso c c') (d₂ : CptIso c₂ c₂') (hB : d.eB = d₂.eB) :
    (cptIsoProd d d₂ hB).eB = d₂.eB := rfl

end Prod

section BC

variable {X₂ B₂ X₁ B₁ B₂' B₁' : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  {g₂ : B₂' ⟶ B₂} {g₁ : B₁' ⟶ B₁}

set_option backward.isDefEq.respectTransparency false in
/-- **Base change of a `CptIso`** along an isomorphism of the new bases. -/
def cptIsoBC (d : CptIso c₂ c₁) (eB' : B₂' ≅ B₁') (hg : g₂ ≫ d.eB.hom = eB'.hom ≫ g₁) :
    CptIso (c₂.baseChange g₂) (c₁.baseChange g₁) where
  eX := pbIso d.eX eB' d.eB (cptIso_hfX d) hg
  eB := eB'
  eZ := pbIso d.eZ eB' d.eB (cptIso_hZ d) hg
  eP := pbIso d.eP eB' d.eB d.hf hg
  hj := by
    dsimp only [Cpt.baseChange]
    ext <;> simp [pbIso_hom, d.hj]
  hi := by
    dsimp only [Cpt.baseChange]
    ext <;> simp [pbIso_hom, d.hi]
  hf := by
    dsimp only [Cpt.baseChange]
    simp [pbIso_hom]

end BC

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_CubeI =====
section

/-!
# S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube

For `d : CptIso c₂ c₁`, `eB' : B₂' ≅ B₁'` with `g₂ ≫ σ_B = eB' ≫ g₁` and `d' = itCptIso d eB' hg`
(S4-EtArith-A ItSig): the closed base change `itClosedNat` (S4-EtPBC-C1) commutes with the closed halves
`trI` of the transports `extTr d`, `extTr d'`, up to the `pullCompIso'` faces of the cube:
**`cubeI`**, by `trI_hom_app` (both halves are base change cells) and C1's `paste_nested` (twice).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

variable {X₂ B₂ X₁ B₁ B₂' B₁' : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  {g₂ : B₂' ⟶ B₂} {g₁ : B₁' ⟶ B₁} (d : CptIso c₂ c₁) (eB' : B₂' ≅ B₁')
  (hg : g₂ ≫ d.eB.hom = eB'.hom ≫ g₁)

/-- `itClosedNat` unfolded (`rfl` with the definition's own text: kernel-cheap). -/
theorem itClosedNat_eq {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) :
    itClosedNat Λ c g = (asIso (bcCell Λ (pullback.fst c.i (itgP c g)) (itgP c g) c.i (pullback.snd c.i (itgP c g))
      pullback.condition.symm) : push c.i Λ ⋙ pull (itgP c g) Λ ≅ pull (itgZ c g) Λ ⋙ push (itCpt c g).i Λ) := rfl

section Gen

variable {X Y X₁ Y₁ X₂ Y₂ X'' Y'' : Scheme.{u}} {h : X ⟶ Y} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂} {h'' : X'' ⟶ Y''}
  {ιX₁ : X₁ ⟶ X} {ιY₁ : Y₁ ⟶ Y} {ιX₂ : X'' ⟶ X₁} {ιY₂ : Y'' ⟶ Y₁}
  {κX₁ : X₂ ⟶ X} {κY₁ : Y₂ ⟶ Y} {κX₂ : X'' ⟶ X₂} {κY₂ : Y'' ⟶ Y₂} {ιX : X'' ⟶ X} {ιY : Y'' ⟶ Y}

/-- **Generic closed face of the cube**: two nested base change pastings of the same outer square agree
(`paste_nested` twice; all schemes and maps are variables, so the kernel compares object forms cheaply). -/
theorem cube_closed_gen (w₁ : h₁ ≫ ιY₁ = ιX₁ ≫ h) (w₂ : h'' ≫ ιY₂ = ιX₂ ≫ h₁)
    (v₁ : h₂ ≫ κY₁ = κX₁ ≫ h) (v₂ : h'' ≫ κY₂ = κX₂ ≫ h₂)
    (hX : ιX = ιX₂ ≫ ιX₁) (hY : ιY = ιY₂ ≫ ιY₁) (hX' : ιX = κX₂ ≫ κX₁) (hY' : ιY = κY₂ ≫ κY₁)
    (w : h'' ≫ ιY = ιX ≫ h) (G : EtSh Λ X) :
    (pullCompIso' Λ ιY₂ ιY₁ ιY hY).hom.app ((push h Λ).obj G) ≫
      (pull ιY₂ Λ).map ((bcCell Λ ιX₁ ιY₁ h h₁ w₁).app G) ≫
      (bcCell Λ ιX₂ ιY₂ h₁ h'' w₂).app ((pull ιX₁ Λ).obj G) ≫
      (push h'' Λ).map ((pullCompIso' Λ ιX₂ ιX₁ ιX hX).inv.app G ≫ (pullCompIso' Λ κX₂ κX₁ ιX hX').hom.app G) =
    (pullCompIso' Λ κY₂ κY₁ ιY hY').hom.app ((push h Λ).obj G) ≫
      (pull κY₂ Λ).map ((bcCell Λ κX₁ κY₁ h h₂ v₁).app G) ≫
      (bcCell Λ κX₂ κY₂ h₂ h'' v₂).app ((pull κX₁ Λ).obj G) := by
  have e1 := paste_nested (Λ := Λ) ιX₁ ιY₁ h h₁ w₁ ιX₂ ιY₂ h'' w₂ ιX ιY hX hY w G
  have e2 := paste_nested (Λ := Λ) κX₁ κY₁ h h₂ v₁ κX₂ κY₂ h'' v₂ ιX ιY hX' hY' w G
  have e1' := e1 =≫ (push h'' Λ).map ((pullCompIso' Λ ιX₂ ιX₁ ιX hX).inv.app G ≫
    (pullCompIso' Λ κX₂ κX₁ ιX hX').hom.app G)
  repeat rw [Category.assoc] at e1'
  rw [← Functor.map_comp, Iso.hom_inv_id_app_assoc] at e1'
  exact e1'.trans e2.symm

end Gen

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkC =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C): the outer cube of `openKeyIso`

Generic in the eight schemes. For the base change square `β = bcCell (jP, j, hZ, hY)` (in `openKeyIso`:
`lsqP`), its copy `β₁` on the other side of a map of squares `(sPZ, sZ, sPY, sY)` (a σ-structure), and the
four side faces (`γ`, `γ'` base change cells, `θd`, `θc` the `sqQ` isos):
* `sqQ_hom_app_pc'`: `sqQ` as a `pullCompIso'` zig-zag;
* `okCell`: the cube of cells commutes (from `cube_closed_gen`);
* **`okCube`**: the cube of derived base change morphisms `bcMorSq` commutes (KsGenB `bcCube`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate

universe u

variable {Λ : Type u} [CommRing Λ]

/-- `sqQ` as a `pullCompIso'` zig-zag through `h' ≫ ιY`. -/
theorem sqQ_hom_app_pc' {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) (F : EtSh Λ Y) :
    (sqQ ιX ιY h h' w).hom.app F = (pullCompIso' Λ h' ιY (h' ≫ ιY) rfl).inv.app F ≫
      (pullCompIso' Λ ιX h (h' ≫ ιY) w).hom.app F := by
  rw [sqQ_hom_app, pullCompIso', pullCompIso', Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, Category.assoc,
    show (pullCongr Λ (rfl : h' ≫ ιY = h' ≫ ιY)).inv.app F = 𝟙 _ from rfl, Category.id_comp]

section OkCube

variable {PZ Z PY Y PZ₁ Z₁ PY₁ Y₁ : Scheme.{u}}
  {hZ : PZ ⟶ Z} {hY : PY ⟶ Y} {jP : PY ⟶ PZ} {j : Y ⟶ Z}
  {hZ₁ : PZ₁ ⟶ Z₁} {hY₁ : PY₁ ⟶ Y₁} {jP₁ : PY₁ ⟶ PZ₁} {j₁ : Y₁ ⟶ Z₁}
  {sPZ : PZ₁ ⟶ PZ} {sZ : Z₁ ⟶ Z} {sPY : PY₁ ⟶ PY} {sY : Y₁ ⟶ Y}
  (wβ : hY ≫ j = jP ≫ hZ) (wβ₁ : hY₁ ≫ j₁ = jP₁ ≫ hZ₁) (wγ : hZ₁ ≫ sZ = sPZ ≫ hZ)
  (wγ' : hY₁ ≫ sY = sPY ≫ hY) (wd : sY ≫ j = j₁ ≫ sZ) (wc : sPY ≫ jP = jP₁ ≫ sPZ)

/-- **The cube of cells** behind `okCube`. -/
theorem okCell (X : EtSh Λ PZ) :
    (sqQ j₁ j sZ sY wd).hom.app ((push hZ Λ).obj X) ≫ (pull j₁ Λ).map ((bcCell Λ sPZ sZ hZ hZ₁ wγ).app X) ≫
        (bcCell Λ jP₁ j₁ hZ₁ hY₁ wβ₁).app ((pull sPZ Λ).obj X) =
      (pull sY Λ).map ((bcCell Λ jP j hZ hY wβ).app X) ≫ (bcCell Λ sPY sY hY hY₁ wγ').app ((pull jP Λ).obj X) ≫
        (push hY₁ Λ).map ((sqQ jP₁ jP sPZ sPY wc).hom.app X) := by
  have w : hY₁ ≫ (sY ≫ j) = (sPY ≫ jP) ≫ hZ := by
    rw [reassoc_of% wγ', wβ, Category.assoc]
  have CC := cube_closed_gen (Λ := Λ) wγ wβ₁ wβ wγ' wc wd rfl rfl w X
  have CC' := CC =≫ (push hY₁ Λ).map ((pullCompIso' Λ sPY jP (sPY ≫ jP) rfl).inv.app X ≫
    (pullCompIso' Λ jP₁ sPZ (sPY ≫ jP) wc).hom.app X)
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app_assoc,
    Iso.inv_hom_id_app] at CC'
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at CC'
  rw [sqQ_hom_app_pc', sqQ_hom_app_pc', Category.assoc, CC', Iso.inv_hom_id_app_assoc]

end OkCube

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkJ =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step L): the lsh face of `openKeyIso`

Generic in three schemes `U, Z, Zb`: an étale `j : U ⟶ Z` factoring as `jb ≫ m` (`lsqX`: `𝟙 ≫ j = jb ≫ m`),
and a map of this data `(sU, sZ, sZb)`. **`okCellJ`**: the `lshCell` of `lsqX` (with `pullIdIso`) commutes
with the σ-cells (`trJ` of both sides, `sqQ`). From `cubeJ_gen` and the `pullIdIso` unitors.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

/-- A `pullCompIso'` zig-zag does not depend on the middle composite. -/
theorem pc'_zigzag {A B C B' : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (g' : A ⟶ B') (f' : B' ⟶ C)
    (gf₁ gf₂ : A ⟶ C) (h : gf₁ = gf₂) (e₁ : gf₁ = g ≫ f) (e₁' : gf₁ = g' ≫ f') (e₂ : gf₂ = g ≫ f)
    (e₂' : gf₂ = g' ≫ f') (F : EtSh Λ C) :
    (pullCompIso' Λ g f gf₁ e₁).inv.app F ≫ (pullCompIso' Λ g' f' gf₁ e₁').hom.app F =
      (pullCompIso' Λ g f gf₂ e₂).inv.app F ≫ (pullCompIso' Λ g' f' gf₂ e₂').hom.app F := by
  subst h
  obtain rfl : e₂ = e₁ := rfl
  obtain rfl : e₂' = e₁' := rfl
  rfl

/-- The unitor zig-zag: `𝟙^* e^* ≅ (e)^* ≅ e^* 𝟙^*` is `pullIdIso` then `e^*(pullIdIso⁻¹)`. -/
theorem pc'_unit_zigzag {W' W : Scheme.{u}} (e : W' ⟶ W) (F : EtSh Λ W) :
    (pullCompIso' Λ (𝟙 W') e e (Category.id_comp e).symm).inv.app F ≫
      (pullCompIso' Λ e (𝟙 W) e (Category.comp_id e).symm).hom.app F =
    (pullIdIso Λ W').hom.app ((pull e Λ).obj F) ≫
      (pull e Λ).map ((pullIdIso Λ W).inv.app F : F ⟶ (pull (𝟙 W) Λ).obj F) := by
  have h1 := (Iso.hom_comp_eq_id ((pullCompIso' Λ (𝟙 W') e e (Category.id_comp e).symm).app F)).1
    (pullIdIso_left e F)
  rw [Iso.app_inv] at h1
  have h3 : (pullCompIso' Λ e (𝟙 W) e (Category.comp_id e).symm).hom.app F =
      (pull e Λ).map ((pullIdIso Λ W).inv.app F : F ⟶ (pull (𝟙 W) Λ).obj F) := by
    calc (pullCompIso' Λ e (𝟙 W) e (Category.comp_id e).symm).hom.app F
        = (pullCompIso' Λ e (𝟙 W) e (Category.comp_id e).symm).hom.app F ≫
            ((pull e Λ).map ((pullIdIso Λ W).hom.app F) ≫ (pull e Λ).map ((pullIdIso Λ W).inv.app F)) := by
          rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
          exact (Category.comp_id _).symm
      _ = (pull e Λ).map ((pullIdIso Λ W).inv.app F : F ⟶ (pull (𝟙 W) Λ).obj F) := by
          rw [← Category.assoc, pullIdIso_right, Category.id_comp]
  rw [← h1, h3]

section LshFace

end LshFace

end RamanujanPetersson.EtArithA

end

end


