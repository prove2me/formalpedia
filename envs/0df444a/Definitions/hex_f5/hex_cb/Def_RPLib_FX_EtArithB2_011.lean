-- Prove2me | Definitions.hex_f5.hex_cb.Def_RPLib_FX_EtArithB2_011
-- name    : RPLib_FX_EtArithB2_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:01:15.696039+00:00
-- url     : https://prove2.me/theorems/f5cb6224-ae26-5977-9751-76d2eb2f1d8e
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 011
-- statement:
--   File 011 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResFibIso`: S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear
--   * `S4.Def_RP_EtArith_B2_ResPU`: S4-EtArith-B2 (9) R5-B K1: `pullResIso` in unit form; on pulled-back sections it is the identity
--   * `S4.Def_RP_EtArith_B2_ResPC`: S4-EtArith-B2 (9) R5-B B3: `pullCompIso'` commutes with `resSc` (through `pullResApp`)
--   * `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
--   * `S4.Def_RP_EtArith_B2_ResH`: S4-EtArith-B2 (9) R2c: change of rings on etale cohomology
--   * `S4.Def_RP_EtArith_B2_ResW`: S4-EtArith-B2 (9) R5c: restriction of scalars of Weil sheaves; Frobenius along `compLvl`
--   * `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_9a.hex_85.Def_RPLib_FX_EtArithB2_009

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 011

Declarations of the formalization of restriction of scalars resSc along a ring map Λ' → Λ for étale
sheaves (compatibility with pull, push, j_!, i_* j_!, tensor products and Weil structures; the induced map
resH on Ext), the level map lvl : (R^q f_! K')_s → (R^q f_! K)_s along a reduction map K' → resSc K at a
geometric point (via proper base change), its surjectivity (lvl_surjective_of_stalk), its bijectivity after
Λ ⊗_Λ' - (lvl_tens_bijective) and its compatibility with the arithmetic Frobenius (lvl_arith), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B2_ResFibIso`: S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear
* `S4.Def_RP_EtArith_B2_ResPU`: S4-EtArith-B2 (9) R5-B K1: `pullResIso` in unit form; on pulled-back sections it is the identity
* `S4.Def_RP_EtArith_B2_ResPC`: S4-EtArith-B2 (9) R5-B B3: `pullCompIso'` commutes with `resSc` (through `pullResApp`)
* `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
* `S4.Def_RP_EtArith_B2_ResH`: S4-EtArith-B2 (9) R2c: change of rings on etale cohomology
* `S4.Def_RP_EtArith_B2_ResW`: S4-EtArith-B2 (9) R5c: restriction of scalars of Weil sheaves; Frobenius along `compLvl`
* `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResFibIso =====
section

/-!
# S4-EtArith-B2 (9) R4d: object-level coefficient isos on fibres; `pbcEquivC` is linear

`pullResApp`, `extResApp` (the functor isos at an object, composites written out), `fibResIsoG c ι K :
c.ext (ι^* (resSc K)) ≅ resSc (c.ext (ι^* K))`; **`pbcEquivC_smul`**; the fibre sheaf `fibSh c s R F`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLin

universe u

section Iso

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- `extResIso` at an object, with the composites written out. -/
def extResApp {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (G : EtSh Λ X) :
    (c.ext Λ').obj ((resSc φ X).obj G) ≅ (resSc φ c.P).obj ((c.ext Λ).obj G) :=
  (extResIso φ c).app G

/-- `c.ext (ι^* (resSc K)) ≅ resSc (c.ext (ι^* K))`. -/
def fibResIsoG {X' B' X : Scheme.{u}} {f' : X' ⟶ B'} (c : Cpt f') (ι : X' ⟶ X) (K : EtSh Λ X) :
    (c.ext Λ').obj ((pull ι Λ').obj ((resSc φ X).obj K)) ≅ (resSc φ c.P).obj ((c.ext Λ).obj ((pull ι Λ).obj K)) :=
  (c.ext Λ').mapIso (pullResApp φ ι K) ≪≫ extResApp φ c _

end Iso

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResPU =====
section

/-!
# S4-EtArith-B2 (9) R5-B K1: `pullResIso` in unit form; on pulled-back sections it is the identity
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- **`pullResIso` in unit form**: `f'^* res K ⟶ res f^* K` is the mate of `res f_* = f'_* res`. -/
theorem pullResIso_unit {X Y : Scheme.{u}} (f : X ⟶ Y) (K : EtSh Λ Y) :
    (pullAdj f Λ').unit.app ((resSc φ Y).obj K) ≫ (push f Λ').map ((pullResApp φ f K).hom) =
      (resSc φ Y).map ((pullAdj f Λ).unit.app K) ≫ (pushResIso φ f).hom.app ((pull f Λ).obj K) := by
  apply ((resCoextAdj φ Y).homEquiv _ _).injective
  have h := unit_conjugateEquiv_symm ((pullAdj f Λ).comp (resCoextAdj φ X))
    ((resCoextAdj φ Y).comp (pullAdj f Λ')) (pushCoextIso φ f).symm.hom K
  simp only [Adjunction.comp_unit_app] at h
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h2 : (resCoextAdj φ Y).unit.app K ≫ (coextSc φ Y).map ((resSc φ Y).map ((pullAdj f Λ).unit.app K) ≫
      (pushResIso φ f).hom.app ((pull f Λ).obj K)) = ((pullAdj f Λ).unit.app K ≫ (push f Λ).map
      ((resCoextAdj φ X).unit.app ((pull f Λ).obj K))) ≫
      (pushCoextIso φ f).symm.hom.app ((pull f Λ ⋙ resSc φ X).obj K) := by
    have n := (resCoextAdj φ Y).unit.naturality ((pullAdj f Λ).unit.app K)
    simp only [Functor.id_map, Functor.comp_map] at n
    rw [pushResIso, Iso.refl_hom, NatTrans.id_app]
    erw [Category.comp_id]
    refine n.symm.trans ?_
    erw [resCoext_unit_push]
    rw [Category.assoc]
    rfl
  rw [h2, h, Category.assoc, Functor.map_comp]
  rfl

/-- **`pullResIso` on pulled-back sections**: `pbSec' f x ↦ pbSec f x`. -/
theorem pullResApp_pbSec {X Y : Scheme.{u}} (f : X ⟶ Y) (K : EtSh Λ Y) {V : Y.Etale}
    (x : K.obj.obj (op V)) :
    (((pullResApp φ f K).hom.hom.app (op ((etPull f).obj V))).hom
      (pbSec (Λ := Λ') f (F := (resSc φ Y).obj K) x)) =
      (pbSec (Λ := Λ) f x : ((resSc φ X).obj ((pull f Λ).obj K)).obj.obj (op ((etPull f).obj V))) := by
  have h := congrArg (fun g => (g.hom.app (op V)).hom x) (pullResIso_unit φ f K)
  exact h

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResPC =====
section

/-!
# S4-EtArith-B2 (9) R5-B B3: `pullCompIso'` commutes with `resSc` (through `pullResApp`)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- `pullResApp` on a restricted pulled-back section. -/
theorem pullResApp_pbSecO {X Y : Scheme.{u}} (f : X ⟶ Y) (K : EtSh Λ Y) {V : Y.Etale} {Z : X.Etale}
    (b : op ((etPull f).obj V) ⟶ op Z) (x : K.obj.obj (op V)) :
    (((pullResApp φ f K).hom.hom.app (op Z)).hom
      ((((pull f Λ').obj ((resSc φ Y).obj K)).obj.map b).hom (pbSec (Λ := Λ') f (F := (resSc φ Y).obj K) x))) =
      ((((pull f Λ).obj K).obj.map b).hom (pbSec (Λ := Λ) f x) :
        ((resSc φ X).obj ((pull f Λ).obj K)).obj.obj (op Z)) := by
  rw [nat_apply]
  exact congrArg (((resSc φ X).obj ((pull f Λ).obj K)).obj.map b).hom (pullResApp_pbSec φ f K x)

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLshC =====
section

/-!
# S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`

`pullCompIso_res[_inv]`, `pullCongr_res`, `pullResApp_nat`, `sqQ_res`, **`lshCell_res`**, **`trJ_res`**,
`extResIso_hom_app`, `pushRes_map`, **`extTr_res`**. Kernel note: naturality squares of concrete cells go through
the generic `nat_comp_gen` (a kernel defeq `(F ⋙ G).map g = G.map (F.map g)` at a concrete cell `g` times out).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- **`pullCongr` commutes with `resSc`.** -/
@[reassoc]
theorem pullCongr_res {A B : Scheme.{u}} {f f' : A ⟶ B} (h : f = f') (K : EtSh Λ B) :
    (pullCongr Λ' h).hom.app ((resSc φ B).obj K) ≫ (pullResApp φ f' K).hom =
      (pullResApp φ f K).hom ≫ (resSc φ A).map ((pullCongr Λ h).hom.app K) := by
  subst h
  simp only [pullCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  erw [Category.comp_id]

section SqQ

end SqQ

section Cell

end Cell

section Tr

open RamanujanPetersson.EtCompact

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

theorem extResIso_hom_app (c : Cpt f₁) (F : EtSh Λ X₁) :
    (extResIso φ c).hom.app F = (push c.i Λ').map ((lshResIso φ c.j).hom.app F) := by
  simp only [extResIso, pushResIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rfl

end Tr

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResH =====
section

/-!
# S4-EtArith-B2 (9) R2c: change of rings on etale cohomology

`resH φ F n : H^n(X, F) →+ H^n(X, resSc F)`: apply the exact functor `resSc` to `Ext^n(Λ_X, F)` and precompose
with `unitSc : Λ'_X ⟶ resSc (Λ_X)` (one instance of the generic `extMapU`; unfold with
`rw [resH, extMapU_apply]`). Natural in `F` (`resH_Hmap`), injective in degree 1 (`resH_one_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) (X : Scheme.{u})

/-- **Change of rings on cohomology** `H^n(X, F) →+ H^n(X, resSc F)`. -/
def resH (F : EtSh Λ X) (n : ℕ) : H Λ F n →+ H Λ' ((resSc φ X).obj F) n :=
  extMapU (resSc φ X) (unitSc φ X) F n

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResW =====
section

/-!
# S4-EtArith-B2 (9) R5c: restriction of scalars of Weil sheaves; Frobenius along `compLvl`

* **`resW φ W`**: a Weil sheaf over `Λ` restricted to `Λ'` (`G = resSc W.G`, `φ = pullResApp ≪≫ resSc φ_W`);
  `resWMap`: restriction of a Weil map.
* `compLvl_comm` (algebra): the level composite `e₄⁻¹ ∘ r⁻¹ ∘ e₂ ∘ a ∘ e₁` intertwines endomorphisms when its
  pieces do (the shape of the Frobenius compatibility of `lvl`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

section Alg

end Alg

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) {X : Scheme.{u}} {σ : X ≅ X}

/-- **Restriction of scalars of a Weil sheaf**: `G = resSc W.G`, `φ = pullResApp ≪≫ resSc φ_W`. -/
def resW (W : WeilSh Λ σ) : WeilSh Λ' σ where
  G := (resSc φ X).obj W.G
  φ := pullResApp φ σ.hom W.G ≪≫ (resSc φ X).mapIso W.φ

theorem resW_G (W : WeilSh Λ σ) : (resW φ W).G = (resSc φ X).obj W.G :=
  rfl

theorem resW_φ (W : WeilSh Λ σ) : (resW φ W).φ = pullResApp φ σ.hom W.G ≪≫ (resSc φ X).mapIso W.φ :=
  rfl

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResTrE =====
section

/-!
# S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`

`fibResIsoG_hom`, `extResApp_hom`, `extTrApp_hom` (unfolding lemmas), `key_gen` (generic), **`trEG_res`**:
`trEG d (res G) (res x) = res (trEG d G x)` up to the comparison isos `extResApp` and `fibResIsoG`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

theorem fibResIsoG_hom {X' B' X : Scheme.{u}} {f' : X' ⟶ B'} (c : Cpt f') (ι : X' ⟶ X) (K : EtSh Λ X) :
    (fibResIsoG φ c ι K).hom =
      (c.ext Λ').map (pullResApp φ ι K).hom ≫ (extResIso φ c).hom.app ((pull ι Λ).obj K) :=
  rfl

theorem extResApp_hom {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (G : EtSh Λ X) :
    (extResApp φ c G).hom = (extResIso φ c).hom.app G :=
  rfl

section TrG

end TrG

end RamanujanPetersson.EtArithB2

end

end


