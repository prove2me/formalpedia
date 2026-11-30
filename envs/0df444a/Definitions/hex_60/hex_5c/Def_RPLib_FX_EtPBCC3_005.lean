-- Prove2me | Definitions.hex_60.hex_5c.Def_RPLib_FX_EtPBCC3_005
-- name    : RPLib_FX_EtPBCC3_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T07:25:59.897174+00:00
-- url     : https://prove2.me/theorems/605cd78e-373d-55e6-a90f-340ef598c1a9
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 005
-- statement:
--   File 005 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLin_GenB`: S4-EtLin, GenB: generic scalar compatibility of the comparison composites
--   * `S4.Def_RP_EtLin_HLa`: S4-EtLin, HLa: `closedH` commutes with scalars
--   * `S4.Def_RP_EtPBC_C1_IsoG`: S4-EtPBC-C1, part 4: the generic base change morphism is an isomorphism when `β` is one and `Lc`
--   * `S4.Def_RP_EtPBC_C1_IsoB`: S4-EtPBC-C1, part 5: the base change morphism is an isomorphism along isomorphisms
--   * `S4.Def_RP_EtPBC_C1_CptTr`: S4-EtPBC-C1, part 22: transport of `R^q f_!` along isomorphisms of compactification data (REMEDY_v5 BC-MOR)
--   * `S4.Def_RP_EtPBC_C2_EFree`: S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)
--   * `S4.Def_RP_EtPBC_C2_HPullG`: S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)
--   * `S4.Def_RP_EtPBC_C2_ExtTrE`: S4-EtPBC-C2, part 5b: `Ext^n(Λ_P, c.ext F)` along an isomorphism of compactification data
--   * `S4.Def_RP_EtPBC_C2_FibBC`: S4-EtPBC-C2, part 6: fibre transport for base-changed compactifications (FIB-TR)
--   * `S4.Def_RP_EtPBC_C3_Tw`: S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_5d.hex_8e.Def_RPLib_FX_EtPBCC3_045

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 005

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLin_GenB`: S4-EtLin, GenB: generic scalar compatibility of the comparison composites
* `S4.Def_RP_EtLin_HLa`: S4-EtLin, HLa: `closedH` commutes with scalars
* `S4.Def_RP_EtPBC_C1_IsoG`: S4-EtPBC-C1, part 4: the generic base change morphism is an isomorphism when `β` is one and `Lc`
* `S4.Def_RP_EtPBC_C1_IsoB`: S4-EtPBC-C1, part 5: the base change morphism is an isomorphism along isomorphisms
* `S4.Def_RP_EtPBC_C1_CptTr`: S4-EtPBC-C1, part 22: transport of `R^q f_!` along isomorphisms of compactification data (REMEDY_v5 BC-MOR)
* `S4.Def_RP_EtPBC_C2_EFree`: S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)
* `S4.Def_RP_EtPBC_C2_HPullG`: S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)
* `S4.Def_RP_EtPBC_C2_ExtTrE`: S4-EtPBC-C2, part 5b: `Ext^n(Λ_P, c.ext F)` along an isomorphism of compactification data
* `S4.Def_RP_EtPBC_C2_FibBC`: S4-EtPBC-C2, part 6: fibre transport for base-changed compactifications (FIB-TR)
* `S4.Def_RP_EtPBC_C3_Tw`: S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLin_GenB =====
section

/-!
# S4-EtLin, GenB: generic scalar compatibility of the comparison composites

Proved once over abstract categories, with the `HasExt` instances as implicit binders (so that a concrete
instantiation carries exactly the instance terms of its expected type; kernel cost, see
`scratch/kb/kernel_tax_raw_hasext.md`):
* `adjIso_smul` (`extAdjEquiv.symm ≫ extIsoLeft`, the shape of `closedH`), `lerayIso_smul`
  (`lerayRowEquiv ≫ extIsoLeft`, the shape of `lerayPushEquiv`), `edgeIso_smul` (`edgeEquiv ≫ extIsoLeft`, the
  shape of `acyclicPushEquiv`), `postcomp_smul`;
* `AddEquiv.trans_smul'`, `AddEquiv.symm_smul'`: scalar compatibility passes to composites and inverses.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe w v u v' u'

section Mod

variable {R : Type*} [Ring R] {M N P : Type*} {_ : AddCommGroup M} {_ : AddCommGroup N} {_ : AddCommGroup P}
  {_ : Module R M} {_ : Module R N} {_ : Module R P}

theorem trans_smul' (e : M ≃+ N) (f : N ≃+ P) (he : ∀ (r : R) (x : M), e (r • x) = r • e x)
    (hf : ∀ (r : R) (y : N), f (r • y) = r • f y) (r : R) (x : M) : (e.trans f) (r • x) = r • (e.trans f) x := by
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, he, hf]

theorem symm_smul' (e : M ≃+ N) (he : ∀ (r : R) (x : M), e (r • x) = r • e x) (r : R) (y : N) :
    e.symm (r • y) = r • e.symm y := by
  apply e.injective
  rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Mod

section Gen

variable {R : Type*} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] {hC : HasExt.{w} C}

theorem extIsoLeft_smul {A A' : C} (e : A ≅ A') (B : C) (n : ℕ) (r : R) (x : Ext A' B n) :
    extIsoLeft e B n (r • x) = r • extIsoLeft e B n x :=
  Ext.comp_smul _ x (zero_add n) r

end Gen

section Adj

variable {R : Type*} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear R D] {hC : HasExt.{w} C} {hD : HasExt.{w} D}
  {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G.Linear R] [EnoughInjectives D] [L.PreservesMonomorphisms]

/-- The composite `extAdjEquiv.symm ≫ extIsoLeft` (the shape of `closedH`) commutes with scalars. -/
theorem adjIso_smul (A : C) {A' : D} (e : A' ≅ L.obj A) (B : D) (n : ℕ) (r : R) (x : Ext A (G.obj B) n) :
    ((extAdjEquiv adj A B n).symm.trans (extIsoLeft e B n)) (r • x) =
      r • ((extAdjEquiv adj A B n).symm.trans (extIsoLeft e B n)) x :=
  trans_smul' _ _ (symm_smul' _ (extAdjMap_smul adj A B n)) (extIsoLeft_smul e B n) r x

end Adj

section Ler

end Ler

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtLin_HLa =====
section

/-!
# S4-EtLin, HLa: `closedH` commutes with scalars

`closedH_smul` (an instance of the generic `adjIso_smul`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable (Λ : Type u) [CommRing Λ]

section Adj

variable {Z X : Scheme.{u}}

theorem closedH_smul (i : Z ⟶ X) [IsClosedImmersion i] (G : EtSh Λ Z) (n : ℕ) (r : Λ)
    (x : H Λ ((push i Λ).obj G) n) : closedH Λ i G n (r • x) = r • closedH Λ i G n x :=
  adjIso_smul (pullAdj i Λ) (unitSh Λ X) (pullConst Λ i (ModuleCat.of Λ Λ)).symm G n r x

end Adj

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtPBC_C1_IsoG =====
section

/-!
# S4-EtPBC-C1, part 4: the generic base change morphism is an isomorphism when `β` is one and `Lc`
preserves injectives

Then `Lc I` is an injective resolution of `Lc X` (`EtCompact.injResMap`), the lift `Lc I ⟶ Lc I` is homotopic to
the identity (`descRHomotopy`), and `bcMorRes` is a composite of isomorphisms. **`isIso_bcMorGen`**.
-/

set_option autoImplicit false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology]
  (β : R ⋙ Ld ⟶ Lc ⋙ R')

set_option backward.isDefEq.respectTransparency false in
theorem injResMap_ι_f_zero [Lc.PreservesInjectiveObjects] {X : C} (I : InjectiveResolution X) :
    (EtCompact.injResMap Lc I).ι.f 0 = Lc.map (I.ι.f 0) := by
  simp [EtCompact.injResMap]

instance isIso_betaCx [IsIso β] (K : CochainComplex C ℕ) : IsIso (betaCx R R' Lc Ld β K) := by
  have : ∀ n, IsIso ((betaCx R R' Lc Ld β K).f n) := fun n => by
    rw [betaCx_f]; exact NatIso.isIso_app_of_isIso β _
  exact HomologicalComplex.Hom.isIso_of_components _

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C1_IsoB =====
section

/-!
# S4-EtPBC-C1, part 5: the base change morphism is an isomorphism along isomorphisms

* `isIso_mate_of_equiv` (generic): the mate of an iso square is an iso when the two "horizontal" adjunctions
  have invertible units and counits (via Mathlib's `iterated_mateEquiv_conjugateEquiv`).
* `isIso_bcCell_of_isIso`: `bcCell` is an iso when `ιX`, `ιY` are isomorphisms of schemes.
* `isIso_bcMorSq_of_isIso`, **`isIso_bcMor`**: `bcMor c g q F` is an iso whenever `g` is an isomorphism.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Generic

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
  {F₁ : A ⥤ C} {U₁ : C ⥤ A} {F₂ : B ⥤ D} {U₂ : D ⥤ B}
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : F₁ ⊣ U₁) (adj₄ : F₂ ⊣ U₂)

/-- **The mate of an iso is an iso** when the horizontal adjunctions are equivalences. -/
theorem isIso_mate_of_equiv [IsIso adj₃.counit] [IsIso adj₄.counit] [IsIso adj₄.unit]
    (α : TwoSquare F₁ L₁ L₂ F₂) [IsIso α.natTrans] : IsIso (mateEquiv adj₁ adj₂ α).natTrans := by
  have hc : IsIso (conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) α.natTrans) := by
    infer_instance
  rw [← iterated_mateEquiv_conjugateEquiv] at hc
  have h1 : ∀ d : D, IsIso ((mateEquiv adj₁ adj₂ α).natTrans.app (U₂.obj d)) := fun d => by
    have e := mateEquiv_counit adj₄ adj₃ (mateEquiv adj₁ adj₂ α) d
    have : (mateEquiv adj₁ adj₂ α).natTrans.app (U₂.obj d) =
        (F₁.map ((mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ α)).app d) ≫ adj₃.counit.app _) ≫
          inv (R₂.map (adj₄.counit.app d)) := by
      rw [IsIso.eq_comp_inv]
      exact e.symm
    rw [this]
    have : IsIso ((mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ α)).natTrans.app d) := inferInstance
    have : IsIso (F₁.map ((mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ α)).app d)) :=
      Functor.map_isIso F₁ ((mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ α)).natTrans.app d)
    infer_instance
  have : ∀ b : B, IsIso ((mateEquiv adj₁ adj₂ α).natTrans.app b) := fun b => by
    have e : b ≅ U₂.obj (F₂.obj b) := asIso (adj₄.unit.app b)
    rw [NatTrans.isIso_app_iff_of_iso _ e]
    exact h1 _
  exact NatIso.isIso_of_isIso_app _

end Generic

variable (Λ : Type u) [CommRing Λ]

section Sq

variable {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
  (w : h' ≫ ιY = ιX ≫ h)

/-- **`bcCell` is an iso along isomorphisms `ιX`, `ιY`.** -/
instance isIso_bcCell_of_isIso [IsIso ιX] [IsIso ιY] : IsIso (bcCell Λ ιX ιY h h' w) := by
  exact isIso_mate_of_equiv (pullAdj h Λ) (pullAdj h' Λ) (pullAdj ιY Λ) (pullAdj ιX Λ) _

end Sq

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C1_CptTr =====
section

/-!
# S4-EtPBC-C1, part 22: transport of `R^q f_!` along isomorphisms of compactification data (REMEDY_v5 BC-MOR)

For an isomorphism of schemes `e : W ≅ W'`: `pullIsoPushInv : e^* ≅ (e⁻¹)_*`, `pushEquiv`, `lshIsoPush : e_! ≅ e_*`.

`CptIso c₂ c₁` bundles isomorphisms `X₂ ≅ X₁`, `B₂ ≅ B₁`, `Z₂ ≅ Z₁`, `P₂ ≅ P₁` compatible with `j`, `i`, `fbar`
(the isomorphism of the bases need not be over any field). For such `d`:

* `extTr d : c₁.ext ⋙ eP^* ≅ eX^* ⋙ c₂.ext`;
* **`cptNatTr d q : R^q f₁_! ⋙ eB^* ⟶ eX^* ⋙ R^q f₂_!`** (the base change morphism `bcMorSq` of the square
  `(eP, eB, fbar₁, fbar₂)` on `ext`, then `extTr`), an isomorphism (**`cptTr d q`**), natural in `F` by construction.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section IsoSch

variable (Λ : Type u) [CommRing Λ] {W W' : Scheme.{u}} (e : W ≅ W')

/-- `e_* ⋙ (e⁻¹)_* ≅ 𝟭`. -/
def pushHomInv : push e.hom Λ ⋙ push e.inv Λ ≅ 𝟭 (EtSh Λ W) :=
  pushCompIso Λ e.hom e.inv ≪≫ RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) e.hom_inv_id ≪≫
    RamanujanPetersson.EtPBC.EtMV.pushId Λ W

/-- `e^* ⋙ e_* ≅ 𝟭` for an isomorphism `e`. -/
def pullPushNat : pull e.hom Λ ⋙ push e.hom Λ ≅ 𝟭 (EtSh Λ W') :=
  haveI : IsIso (pullAdj e.hom Λ).unit := NatIso.isIso_of_isIso_app _
  (asIso (pullAdj e.hom Λ).unit).symm

/-- **`e^* ≅ (e⁻¹)_*`** for an isomorphism of schemes `e`. -/
def pullIsoPushInv : pull e.hom Λ ≅ push e.inv Λ :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft (pull e.hom Λ) (pushHomInv Λ e).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pullPushNat Λ e) (push e.inv Λ) ≪≫
    Functor.leftUnitor _

/-- The equivalence `e_* : EtSh Λ W ≌ EtSh Λ W'`, with inverse `(e⁻¹)_*`. -/
def pushEquiv : EtSh Λ W ≌ EtSh Λ W' :=
  CategoryTheory.Equivalence.mk (push e.hom Λ) (push e.inv Λ) (pushHomInv Λ e).symm (pushHomInv Λ e.symm)

/-- **`e_! ≅ e_*`** for an isomorphism of schemes `e`. -/
def lshIsoPush : lsh e.hom Λ ≅ push e.hom Λ :=
  (lshPullAdj e.hom Λ).leftAdjointUniq
    ((pushEquiv Λ e).toAdjunction.ofNatIsoRight (pullIsoPushInv Λ e).symm)

end IsoSch

/-- **An isomorphism of compactification data** `c₂ ≅ c₁`: isomorphisms of `X`, of the base, of `Z` and of `P`,
compatible with `j`, `i` and `fbar` (the base isomorphism need not be over any field). -/
structure CptIso {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} (c₂ : Cpt f₂) (c₁ : Cpt f₁) where
  /-- the isomorphism of the sources -/
  eX : X₂ ≅ X₁
  /-- the isomorphism of the bases -/
  eB : B₂ ≅ B₁
  /-- the isomorphism of the closures -/
  eZ : c₂.Z ≅ c₁.Z
  /-- the isomorphism of the ambient proper schemes -/
  eP : c₂.P ≅ c₁.P
  hj : c₂.j ≫ eZ.hom = eX.hom ≫ c₁.j
  hi : c₂.i ≫ eP.hom = eZ.hom ≫ c₁.i
  hf : c₂.fbar ≫ eB.hom = eP.hom ≫ c₁.fbar

section CptTr

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

theorem CptIso.hj' : c₁.j ≫ d.eZ.inv = d.eX.inv ≫ c₂.j := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← d.hj, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem CptIso.hi' : c₁.i ≫ d.eP.inv = d.eZ.inv ≫ c₂.i := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← d.hi, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (Λ : Type u) [CommRing Λ]

/-- **The extension functors under `d`**: `c₁.ext ⋙ eP^* ≅ eX^* ⋙ c₂.ext`. -/
def extTr : c₁.ext Λ ⋙ pull d.eP.hom Λ ≅ pull d.eX.hom Λ ⋙ c₂.ext Λ :=
  Functor.isoWhiskerLeft (c₁.ext Λ) (pullIsoPushInv Λ d.eP) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (lsh c₁.j Λ) (pushCompIso Λ c₁.i d.eP.inv ≪≫
      RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) d.hi' ≪≫ (pushCompIso Λ d.eZ.inv c₂.i).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (lsh c₁.j Λ) (lshIsoPush Λ d.eZ.symm).symm ≪≫
      (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) c₁.j d.eZ.inv).symm ≪≫
      RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) d.hj' ≪≫
      RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) d.eX.inv c₂.j ≪≫
      Functor.isoWhiskerRight (lshIsoPush Λ d.eX.symm ≪≫ (pullIsoPushInv Λ d.eX).symm) (lsh c₂.j Λ))
      (push c₂.i Λ) ≪≫
    Functor.associator _ _ _

/-- **Transport of `R^q f_!` along `d`** (natural transformation form):
`R^q f₁_! ⋙ eB^* ⟶ eX^* ⋙ R^q f₂_!`. -/
def cptNatTr (q : ℕ) : c₁.Rshriek Λ q ⋙ pull d.eB.hom Λ ⟶ pull d.eX.hom Λ ⋙ c₂.Rshriek Λ q :=
  (Functor.associator (c₁.ext Λ) ((push c₁.fbar Λ).rightDerived q) (pull d.eB.hom Λ)).hom ≫
    Functor.whiskerLeft (c₁.ext Λ) (bcNat (push c₁.fbar Λ) (push c₂.fbar Λ) (pull d.eP.hom Λ)
      (pull d.eB.hom Λ) (bcCell Λ d.eP.hom d.eB.hom c₁.fbar c₂.fbar d.hf) q) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (extTr d Λ).hom ((push c₂.fbar Λ).rightDerived q) ≫
    (Functor.associator _ _ _).hom

end CptTr

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C2_EFree =====
section

/-!
# S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)

For a geometric point `s` of `B` and an étale sheaf `K` on `B` whose stalk `K_s` is free of rank `r + 1`,
`s^*K ≅ Λ^{r+1}` on `Spec Ω` (**`e_of_freeStalk`**), so `S4-EtPBC-B`'s `proj_stalk` applies
(**`proj_stalk_free`**). No lisse hypothesis: on `Spec Ω` (`Ω` separably closed) the stalk functor at the
unique point is fully faithful (**`ffSpec`**, from `specField_homEquiv` with trivial Galois group), and the
stalk of `s^*K` there is `K_s` (**`stalkPullIso`**: `pullStalkIso` and the point isomorphism induced by the
isomorphism `Spec Ω̄ ≅ Spec Ω` of the geometric point at `⊥`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC

universe u

variable (Λ : Type u) [CommRing Λ]

section Spec

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-- **The stalk functor at the point of `Spec Ω` is fully faithful** (`Ω` separably closed). -/
def ffSpec : ((geomPtAt (specPt Ω)).stalkF Λ).FullyFaithful :=
  haveI := gal_subsingleton (specPt Ω)
  { preimage := fun {F G} f => (specField_homEquiv (specPt Ω) Λ F G).symm
      ⟨f.hom, fun σ => by
        rw [Subsingleton.elim σ 1, map_one, map_one]
        exact LinearMap.ext fun _ => rfl⟩
    map_preimage := fun {F G} f => by
      refine ModuleCat.hom_ext ?_
      exact congrArg Subtype.val ((specField_homEquiv (specPt Ω) Λ F G).apply_symm_apply _)
    preimage_map := fun {F G} φ => (specField_homEquiv (specPt Ω) Λ F G).symm_apply_apply φ }

/-- `κ → κ^sep` is an isomorphism for `κ` separably closed. -/
theorem isIso_algSep (κ : Type u) [Field κ] [IsSepClosed κ] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap κ (SeparableClosure κ)))) := by
  have hb : Function.Bijective (algebraMap κ (SeparableClosure κ)) :=
    ⟨(algebraMap κ (SeparableClosure κ)).injective, IsSepClosed.algebraMap_surjective _ _⟩
  have h0 : IsIso (CommRingCat.ofHom (algebraMap κ (SeparableClosure κ))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  exact (Scheme.Spec.mapIso (asIso (CommRingCat.ofHom (algebraMap κ (SeparableClosure κ)))).op).isIso_hom

end Spec

section Pt

end Pt

end RamanujanPetersson.EtPBC.C2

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

/-- `x ↦ u^* L(x)` on `Ext`, built from Mathlib's `Functor.mapExtAddHom` and `Ext.precomp` (generic; the
`HasExt` instances are implicit). -/
def extPullHom {hC : HasExt.{u} C} {hC' : HasExt.{u} C'} {A M : C} {A' : C'} (u : A' ⟶ L.obj A) (n : ℕ) :
    Ext.{u} A M n →+ Ext.{u} A' (L.obj M) n :=
  ((Ext.mk₀ u).precomp (L.obj M) (zero_add n)).comp (L.mapExtAddHom A M n)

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

/-- C1's `extTr` at `F`, in the form `eP^*(c₁.ext F) ≅ c₂.ext (eX^* F)`. -/
def extTrApp (F : EtSh Λ X₁) :
    (pull d.eP.hom Λ).obj ((c₁.ext Λ).obj F) ≅ (c₂.ext Λ).obj ((pull d.eX.hom Λ).obj F) :=
  (extTr d Λ).app F

end Tr

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C2_FibBC =====
section

/-! # S4-EtPBC-C2, part 6: fibre transport for base-changed compactifications (FIB-TR)

For `c₀ : Cpt f₀` over `B`, `gS : S ⟶ B` and a geometric point `s` of `S` with `s.pt ≫ gS` an isomorphism (a
`K`-rational point when `B = Spec K`), the fibre `fibCpt (c₀.baseChange gS) s` is isomorphic, as compactification
data, to `c₀` (`fibBCIso`, by pullback pasting); hence `H^n_c` of the fibre is `H^n_c` for `c₀`
(`hcTr (fibBCIso c₀ gS s)`, file C2_HcTr). Cases:
`A1.cptOver K gS` (fibres `A1.cpt K`, `fibA1Iso`) and `An.projCpt K n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1

universe u

section Gen
variable {𝒞 : Type*} [Category 𝒞]

theorem isPullback_congr_f {P X Y Z : 𝒞} {fst : P ⟶ X} {snd : P ⟶ Y} {f f' : X ⟶ Z} {g : Y ⟶ Z}
    (hf : f = f') (h : IsPullback fst snd f g) : IsPullback fst snd f' g := by
  subst hf; exact h

theorem isPullback_congr_snd {P X Y Z : 𝒞} {fst : P ⟶ X} {snd snd' : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hs : snd = snd') (h : IsPullback fst snd f g) : IsPullback fst snd' f g := by
  subst hs; exact h

end Gen

section FibBC
variable {X₀ B S : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (gS : S ⟶ B) (s : GeomPt S)

theorem isPb_P : IsPullback (fibι (c₀.baseChange gS).fbar s ≫ pullback.fst c₀.fbar gS)
    (pullback.snd (c₀.baseChange gS).fbar s.pt) c₀.fbar (s.pt ≫ gS) :=
  (IsPullback.of_hasPullback (c₀.baseChange gS).fbar s.pt).paste_horiz
    (IsPullback.of_hasPullback c₀.fbar gS)

end FibBC

section A1

end A1

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C3_Tw =====
section

/-!
# S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)

`K` a field, `N = l^m` with `N Λ = 0`. `T := μ_N(K) ⊗_ℤ Λ` (written `Λ ⊗[ℤ] μ_N(K)` so that `Λ` acts on the
left factor); `Λ(n)` is the constant sheaf with value `T^{⊗n}` (`n ≥ 0`) or `(T^{⊗(-n)})^∨` (`n < 0`).

* `twTEquiv hζ : T ≃ₗ[Λ] Λ` for a primitive `N`-th root of unity `ζ` (`λ ⊗ ζ^k ↦ kλ`); `T` is free of rank one;
* `twM n` (the value of `Λ(n)`), `twMTriv hζ n : twM n ≅ Λ`;
* **`tw K Λ N X n`** (`Λ(n)` on `X`), `twPull f n : f^* Λ(n) ≅ Λ(n)`, `twTriv hζ X n : Λ(n) ≅ Λ`,
  **`twTens X a b : Λ(a) ⊗ Λ(b) ≅ Λ(a + b)`** (through the trivialisations at a chosen root `zeta0`; this is the
  canonical isomorphism, since `twMTriv` at `ζ^u` is `u^(-n)` times `twMTriv` at `ζ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory TensorProduct AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves

universe u

section Mod

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ] (N : ℕ)

/-- `μ_N(K)`, written additively. -/
abbrev MuA : Type u := Additive (rootsOfUnity N K)

/-- **`T := μ_N(K) ⊗_ℤ Λ`** (as `Λ ⊗[ℤ] μ_N(K)`, `Λ` acting on the left factor). -/
abbrev TwT : Type u := Λ ⊗[ℤ] MuA K N

variable {K Λ N} [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hΛ : ((N : ℕ) : Λ) = 0)

/-- `ζ` as a unit. -/
def zetaU : Kˣ := (hζ.isUnit (NeZero.ne N)).unit

theorem isPrimitiveRoot_zetaU : IsPrimitiveRoot (zetaU hζ) N :=
  IsPrimitiveRoot.coe_units_iff.1 (by rw [zetaU, IsUnit.unit_spec]; exact hζ)

end Mod

section Root

variable (K : Type u) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]

theorem exists_primitiveRoot (hN : (N : K) ≠ 0) : ∃ ζ : K, IsPrimitiveRoot ζ N := by
  have : NeZero (N : K) := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N K)
    (Polynomial.degree_cyclotomic_pos N K (NeZero.pos N)).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).1 hζ⟩

/-- A chosen primitive `N`-th root of unity. -/
def zeta0 (hN : (N : K) ≠ 0) : K := Classical.choose (exists_primitiveRoot K N hN)

theorem isPrimitiveRoot_zeta0 (hN : (N : K) ≠ 0) : IsPrimitiveRoot (zeta0 K N hN) N :=
  Classical.choose_spec (exists_primitiveRoot K N hN)

end Root

section Sh

end Sh

end RamanujanPetersson.EtPBC.C3

end

end


