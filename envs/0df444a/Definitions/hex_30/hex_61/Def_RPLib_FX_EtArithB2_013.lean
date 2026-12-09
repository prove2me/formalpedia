-- Prove2me | Definitions.hex_30.hex_61.Def_RPLib_FX_EtArithB2_013
-- name    : RPLib_FX_EtArithB2_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:02:37.906421+00:00
-- url     : https://prove2.me/theorems/3061520b-c6f2-5cee-b0b2-9583a9a7a0b8
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 013
-- statement:
--   File 013 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
--   * `S4.Def_RP_EtArith_B2_ResPC`: S4-EtArith-B2 (9) R5-B B3: `pullCompIso'` commutes with `resSc` (through `pullResApp`)
--   * `S4.Def_RP_EtArith_B2_ResTrI`: S4-EtArith-B2 (9) R5-B B2a: the base change cell `bcCell` (hence `trI`) commutes with `resSc`
--   * `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
--   * `S4.Def_RP_EtArith_B2_ResPHU`: S4-EtArith-B2 (9) R5-B B1, part 1: unit coherence `pullUnit_res` (global sections)
--   * `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
--   * `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_f5.hex_cb.Def_RPLib_FX_EtArithB2_011

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 013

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

* `S4.Def_RP_EtArith_B2_ResLshU`: S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
* `S4.Def_RP_EtArith_B2_ResPC`: S4-EtArith-B2 (9) R5-B B3: `pullCompIso'` commutes with `resSc` (through `pullResApp`)
* `S4.Def_RP_EtArith_B2_ResTrI`: S4-EtArith-B2 (9) R5-B B2a: the base change cell `bcCell` (hence `trI`) commutes with `resSc`
* `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
* `S4.Def_RP_EtArith_B2_ResPHU`: S4-EtArith-B2 (9) R5-B B1, part 1: unit coherence `pullUnit_res` (global sections)
* `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
* `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResLshU =====
section

/-!
# S4-EtArith-B2 (9) R5-B B2b: `lshResIso` in unit form (for `lshAdj` and for `lshPullAdj`)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

section Lsh

end Lsh

section PullRes

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

/-- **`pullIsoRes` commutes with `resSc`.** -/
theorem pullIsoRes_res (N : EtSh Λ X) :
    (pullResApp φ g N).hom ≫ (resSc φ U).map ((pullIsoRes g Λ).hom.app N) =
      (pullIsoRes g Λ').hom.app ((resSc φ X).obj N) ≫ (resGResIso φ g).inv.app N := by
  apply ((pullAdj g Λ').homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    pullResIso_unit, Functor.map_comp, ← Category.assoc]
  have h1 : (pullAdj g Λ).unit.app N ≫ (push g Λ).map ((pullIsoRes g Λ).hom.app N) = (resAdj g Λ).unit.app N :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ N
  have h1' : (pullAdj g Λ').unit.app ((resSc φ X).obj N) ≫
      (push g Λ').map ((pullIsoRes g Λ').hom.app ((resSc φ X).obj N)) =
        (resAdj g Λ').unit.app ((resSc φ X).obj N) := Adjunction.unit_leftAdjointUniq_hom_app _ _ _
  rw [h1', ← resAdj_unit_res, ← h1, Functor.map_comp, pushResIso, Iso.refl_hom, NatTrans.id_app]
  erw [Category.comp_id]
  rfl

theorem pullIsoRes_res_inv (N : EtSh Λ X) :
    (pullIsoRes g Λ').inv.app ((resSc φ X).obj N) ≫ (pullResApp φ g N).hom =
      (resGResIso φ g).inv.app N ≫ (resSc φ U).map ((pullIsoRes g Λ).inv.app N) := by
  have e : (pullResApp φ g N).hom = (pullIsoRes g Λ').hom.app ((resSc φ X).obj N) ≫ (resGResIso φ g).inv.app N ≫
      (resSc φ U).map ((pullIsoRes g Λ).inv.app N) := by
    rw [← Category.assoc, ← pullIsoRes_res, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
  rw [e, Iso.inv_hom_id_app_assoc]

end PullRes

section LshPull

end LshPull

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

/-- **`pullCompIso'` commutes with `resSc`.** -/
theorem pullCompIso'_res {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (h : gf = g ≫ f)
    (K : EtSh Λ C) :
    (pullCompIso' Λ' g f gf h).hom.app ((resSc φ C).obj K) ≫ (pull g Λ').map (pullResApp φ f K).hom ≫
        (pullResApp φ g ((pull f Λ).obj K)).hom =
      (pullResApp φ gf K).hom ≫ (resSc φ A).map ((pullCompIso' Λ g f gf h).hom.app K) := by
  apply pull_hom_ext gf
  intro V x
  have h1 := pullCompIso'_pbSecO (Λ := Λ') g f gf h (F := (resSc φ C).obj K) (𝟙 _) x
  have h2 := pullCompIso'_pbSecO (Λ := Λ) g f gf h (F := K) (𝟙 _) x
  simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply, Category.comp_id] at h1 h2
  rw [sh_comp_apply, sh_comp_apply, h1, ← op_comp, pullMap_pbSec, pullResApp_pbSec φ f K x, pullResApp_pbSecO,
    sh_comp_apply, pullResApp_pbSec φ gf K x]
  rw [← op_comp] at h2
  exact h2.symm

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResTrI =====
section

/-!
# S4-EtArith-B2 (9) R5-B B2a: the base change cell `bcCell` (hence `trI`) commutes with `resSc`
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- **`bcCell` commutes with `resSc`** (`push` commutes with `resSc` on the nose); the cells are abstracted. -/
theorem bcCell_res {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) (G : EtSh Λ X)
    (τ' : (pull ιY Λ').obj ((push h Λ').obj ((resSc φ X).obj G)) ⟶ (push h' Λ').obj ((pull ιX Λ').obj ((resSc φ X).obj G)))
    (hτ' : τ' = (bcCell Λ' ιX ιY h h' w).app ((resSc φ X).obj G))
    (τ : (pull ιY Λ).obj ((push h Λ).obj G) ⟶ (push h' Λ).obj ((pull ιX Λ).obj G))
    (hτ : τ = (bcCell Λ ιX ιY h h' w).app G) :
    τ' ≫ (push h' Λ').map (pullResApp φ ιX G).hom =
      (pullResApp φ ιY ((push h Λ).obj G)).hom ≫ (resSc φ Ys).map τ := by
  apply pull_hom_ext ιY
  intro V x
  rw [sh_comp_apply, bcCell_pbSecN ιX ιY h h' w _ τ' hτ', push_map_sec]
  erw [pullResApp_pbSecO φ ιX G (bcSite ιX ιY h h' w V).op x, sh_comp_apply, pullResApp_pbSec φ ιY ((push h Λ).obj G) x]
  exact (bcCell_pbSecN ιX ιY h h' w G τ hτ x).symm

section Cpt

end Cpt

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

/-- **`pullCompIso` commutes with `resSc`.** -/
@[reassoc]
theorem pullCompIso_res {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (K : EtSh Λ C) :
    (pullCompIso Λ' g f).hom.app ((resSc φ C).obj K) ≫ (pull g Λ').map (pullResApp φ f K).hom ≫
        (pullResApp φ g ((pull f Λ).obj K)).hom =
      (pullResApp φ (g ≫ f) K).hom ≫ (resSc φ A).map ((pullCompIso Λ g f).hom.app K) := by
  apply pull_hom_ext (g ≫ f)
  intro V x
  have h1 := pullCompIso_hom_pbSec (Λ := Λ') g f (F := (resSc φ C).obj K) (𝟙 _) x
  have h2 := pullCompIso_hom_pbSec (Λ := Λ) g f (F := K) (𝟙 _) x
  simp only [op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply, Category.id_comp] at h1 h2
  rw [sh_comp_apply, sh_comp_apply, h1, pullMap_pbSec, pullResApp_pbSec φ f K x, pullResApp_pbSecO,
    sh_comp_apply, pullResApp_pbSec φ (g ≫ f) K x]
  exact h2.symm

/-- `pullCompIso` commutes with `resSc` (inverse form). -/
@[reassoc]
theorem pullCompIso_res_inv {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (K : EtSh Λ C) :
    (pullCompIso Λ' g f).inv.app ((resSc φ C).obj K) ≫ (pullResApp φ (g ≫ f) K).hom =
      (pull g Λ').map (pullResApp φ f K).hom ≫ (pullResApp φ g ((pull f Λ).obj K)).hom ≫
        (resSc φ A).map ((pullCompIso Λ g f).inv.app K) := by
  have h := pullCompIso_res φ g f K
  calc (pullCompIso Λ' g f).inv.app ((resSc φ C).obj K) ≫ (pullResApp φ (g ≫ f) K).hom
      = (pullCompIso Λ' g f).inv.app ((resSc φ C).obj K) ≫ (pullResApp φ (g ≫ f) K).hom ≫
          (resSc φ A).map ((pullCompIso Λ g f).hom.app K) ≫ (resSc φ A).map ((pullCompIso Λ g f).inv.app K) := by
        rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
    _ = (pullCompIso Λ' g f).inv.app ((resSc φ C).obj K) ≫ ((pullCompIso Λ' g f).hom.app ((resSc φ C).obj K) ≫
          (pull g Λ').map (pullResApp φ f K).hom ≫ (pullResApp φ g ((pull f Λ).obj K)).hom) ≫
            (resSc φ A).map ((pullCompIso Λ g f).inv.app K) := by
        rw [h, Category.assoc]
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

section SqQ

variable {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
  (w : h' ≫ ιY = ιX ≫ h)

/-- **`sqQ` commutes with `resSc`.** -/
@[reassoc]
theorem sqQ_res (M : EtSh Λ Y) :
    (Mate.sqQ (Λ := Λ') ιX ιY h h' w).hom.app ((resSc φ Y).obj M) ≫ (pull ιX Λ').map (pullResApp φ h M).hom ≫
        (pullResApp φ ιX ((pull h Λ).obj M)).hom =
      (pull h' Λ').map (pullResApp φ ιY M).hom ≫ (pullResApp φ h' ((pull ιY Λ).obj M)).hom ≫
        (resSc φ Xs).map ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app M) := by
  rw [Mate.sqQ_hom_app, Mate.sqQ_hom_app]
  simp only [Category.assoc]
  rw [pullCompIso_res φ ιX h M, pullCongr_res_assoc, pullCompIso_res_inv_assoc]
  simp only [Functor.map_comp]

end SqQ

section Cell

end Cell

section Tr

open RamanujanPetersson.EtCompact

end Tr

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResPHU =====
section

/-!
# S4-EtArith-B2 (9) R5-B B1, part 1: unit coherence `pullUnit_res` (global sections)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- **Unit coherence**: `pullUnit` commutes with `unitSc` through `pullResApp`. -/
theorem pullUnit_res {X Y : Scheme.{u}} (e : X ⟶ Y) :
    (pullUnit Λ' e).hom ≫ (pull e Λ').map (unitSc φ Y) ≫ (pullResApp φ e (unitSh Λ Y)).hom =
      unitSc φ X ≫ (resSc φ X).map (pullUnit Λ e).hom := by
  apply unit_hom_ext
  rw [secOf_unitSc_comp, secOf_eq_app, secOf_eq_app, pullUnit_one]
  have e1 : (((pullUnit Λ' e).hom ≫ (pull e Λ').map (unitSc φ Y) ≫ (pullResApp φ e (unitSh Λ Y)).hom).hom.app
      (op (etId X))).hom (RamanujanPetersson.EtPBC.EtMV.oneSec Λ' X) =
      ((pullResApp φ e (unitSh Λ Y)).hom.hom.app (op (etId X))).hom ((((pull e Λ').map (unitSc φ Y)).hom.app
        (op (etId X))).hom (((pullUnit Λ' e).hom.hom.app (op (etId X))).hom
          (RamanujanPetersson.EtPBC.EtMV.oneSec Λ' X))) := rfl
  rw [e1, pullUnit_one, pullMap_pbSec]
  have nat := (pullResApp φ e (unitSh Λ Y)).hom.hom.naturality (etIdPull e).hom.op
  have nat' := congrArg (fun g => (ModuleCat.Hom.hom g) (pbSec (Λ := Λ') e
    (((unitSc φ Y).hom.app (op (etId Y))).hom (RamanujanPetersson.EtPBC.EtMV.oneSec Λ' Y)))) nat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at nat'
  rw [nat']
  have hu : ((unitSc φ Y).hom.app (op (etId Y))).hom (RamanujanPetersson.EtPBC.EtMV.oneSec Λ' Y) =
      RamanujanPetersson.EtPBC.EtMV.oneSec Λ Y := (secOf_eq_app _).symm.trans (secOf_unitSc φ Y)
  rw [hu]
  exact congrArg (ModuleCat.Hom.hom (((resSc φ X).obj ((pull e Λ).obj (unitSh Λ Y))).obj.map (etIdPull e).hom.op))
    (pullResApp_pbSec φ e (unitSh Λ Y) (RamanujanPetersson.EtPBC.EtMV.oneSec Λ Y))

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

/-- `pullCompIso'` commutes with `resSc` (inverse form). -/
@[reassoc]
theorem pullCompIso'_res_inv {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (h : gf = g ≫ f)
    (K : EtSh Λ C) :
    (pullCompIso' Λ' g f gf h).inv.app ((resSc φ C).obj K) ≫ (pullResApp φ gf K).hom =
      (pull g Λ').map (pullResApp φ f K).hom ≫ (pullResApp φ g ((pull f Λ).obj K)).hom ≫
        (resSc φ A).map ((pullCompIso' Λ g f gf h).inv.app K) := by
  have h1 := pullCompIso'_res φ g f gf h K
  calc (pullCompIso' Λ' g f gf h).inv.app ((resSc φ C).obj K) ≫ (pullResApp φ gf K).hom
      = (pullCompIso' Λ' g f gf h).inv.app ((resSc φ C).obj K) ≫ (pullResApp φ gf K).hom ≫
          (resSc φ A).map ((pullCompIso' Λ g f gf h).hom.app K) ≫
            (resSc φ A).map ((pullCompIso' Λ g f gf h).inv.app K) := by
        rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
    _ = (pullCompIso' Λ' g f gf h).inv.app ((resSc φ C).obj K) ≫ ((pullCompIso' Λ' g f gf h).hom.app
          ((resSc φ C).obj K) ≫ (pull g Λ').map (pullResApp φ f K).hom ≫
            (pullResApp φ g ((pull f Λ).obj K)).hom) ≫ (resSc φ A).map ((pullCompIso' Λ g f gf h).inv.app K) := by
        rw [h1, Category.assoc]
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

section TrG

end TrG

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibC =====
section

/-!
# S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars

Generic forms `fibCoefG`, `fibTG` (all cells free variables, so the kernel never meets a concrete cell),
`fibCoefG_res`, **`fibTG_res`** (abstract category lemmas `coef_gen`, `tg_gen`), and the two-ring application
wrapper `Ewr` (statements written with `Ewa`/`Ewr` avoid re-checking the `→+`/`≃+` coercion instances on `Ext`
groups in the kernel, about 3-6 s per declaration). The concrete forms are in `ResFibCT`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

section Gen

variable {X₂ B₂ X₁ B₁ Y : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

theorem fibResIsoG_symm_Hiso {X' B' X : Scheme.{u}} {f' : X' ⟶ B'} (c : Cpt f') (ι : X' ⟶ X) (K : EtSh Λ X)
    (q : ℕ) (y : H Λ' ((resSc φ c.P).obj ((c.ext Λ).obj ((pull ι Λ).obj K))) q) :
    Hiso Λ' (fibResIsoG φ c ι K).symm q y =
      Hmap Λ' ((c.ext Λ').map (pullResApp φ ι K).inv) q (Hiso Λ' (extResApp φ c ((pull ι Λ).obj K)).symm q y) := by
  rw [Hiso_eq_Hmap, Hiso_eq_Hmap, Hmap_comp']
  rfl

end Gen

end RamanujanPetersson.EtArithB2

end

end


