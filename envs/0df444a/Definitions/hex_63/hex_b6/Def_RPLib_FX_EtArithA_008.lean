-- Prove2me | Definitions.hex_63.hex_b6.Def_RPLib_FX_EtArithA_008
-- name    : RPLib_FX_EtArithA_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:19:21.082125+00:00
-- url     : https://prove2.me/theorems/63b681e1-7417-5506-8fe5-e556f00a6ce8
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 008
-- statement:
--   File 008 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_OkJ`: S4-EtArith-A, part KEY-SIGMA (face C, step L): the lsh face of `openKeyIso`
--   * `S4.Def_RP_EtArith_A_OkL`: S4-EtArith-A, part KEY-SIGMA (face C, step L in hom form)
--   * `S4.Def_RP_EtArith_A_PrSqT`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): `pullRDerSq` is a base change morphism
--   * `S4.Def_RP_EtArith_A_OkI`: S4-EtArith-A, part KEY-SIGMA (face C, step 4): the inner face of `openKeyIso`
--   * `S4.Def_RP_EtArith_A_OkF`: S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in aligned formula form
--   * `S4.Def_RP_EtArith_A_OkA`: S4-EtArith-A, part KEY-SIGMA (face C): `openKeyIso` in cell form
--   * `S4.Def_RP_EtArith_A_OkK`: S4-EtArith-A, part KEY-SIGMA (face C bridges): `cptTr` and `openKeyIso` in aligned HEq form
--   * `S4.Def_RP_EtArith_A_ArHT`: S4-EtArith-A, part P5e (step E1a): `hcTr` against `trE`
--   * `S4.Def_RP_EtArith_A_ArHU`: S4-EtArith-A, part P5e (step E1): `arithHc` in `ext` form
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_4c.hex_91.Def_RPLib_FX_EtArithA_006
import Definitions.hex_e9.hex_27.Def_RPLib_FX_EtArithA_007

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 008

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_OkJ`: S4-EtArith-A, part KEY-SIGMA (face C, step L): the lsh face of `openKeyIso`
* `S4.Def_RP_EtArith_A_OkL`: S4-EtArith-A, part KEY-SIGMA (face C, step L in hom form)
* `S4.Def_RP_EtArith_A_PrSqT`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): `pullRDerSq` is a base change morphism
* `S4.Def_RP_EtArith_A_OkI`: S4-EtArith-A, part KEY-SIGMA (face C, step 4): the inner face of `openKeyIso`
* `S4.Def_RP_EtArith_A_OkF`: S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in aligned formula form
* `S4.Def_RP_EtArith_A_OkA`: S4-EtArith-A, part KEY-SIGMA (face C): `openKeyIso` in cell form
* `S4.Def_RP_EtArith_A_OkK`: S4-EtArith-A, part KEY-SIGMA (face C bridges): `cptTr` and `openKeyIso` in aligned HEq form
* `S4.Def_RP_EtArith_A_ArHT`: S4-EtArith-A, part P5e (step E1a): `hcTr` against `trE`
* `S4.Def_RP_EtArith_A_ArHU`: S4-EtArith-A, part P5e (step E1): `arithHc` in `ext` form
-/

set_option autoImplicit false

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

section LshFace

variable {U Z Zb : Scheme.{u}} (j : U ⟶ Z) (jb : U ⟶ Zb) [Etale j] [Etale jb] (m : Zb ⟶ Z)
  (wm : 𝟙 U ≫ j = jb ≫ m) (sU : U ⟶ U) (sZ : Z ⟶ Z) (sZb : Zb ⟶ Zb)
  (wj : sU ≫ j = j ≫ sZ) (wjb : sU ≫ jb = jb ≫ sZb) (wq : sZb ≫ m = m ≫ sZ)

/-- **The lsh face of `openKeyIso`** (generic). -/
theorem okCellJ (F : EtSh Λ U) :
    (lshCell Λ jb sZb sU jb wjb).app F ≫
        (pull sZb Λ).map ((lsh jb Λ).map ((pullIdIso Λ U).inv.app F : F ⟶ (pull (𝟙 U) Λ).obj F) ≫
          (lshCell Λ j m (𝟙 U) jb wm).app F) ≫
        (sqQ m m sZ sZb wq).hom.app ((lsh j Λ).obj F) =
      (lsh jb Λ).map ((pullIdIso Λ U).inv.app ((pull sU Λ).obj F) :
          (pull sU Λ).obj F ⟶ (pull (𝟙 U) Λ).obj ((pull sU Λ).obj F)) ≫
        (lshCell Λ j m (𝟙 U) jb wm).app ((pull sU Λ).obj F) ≫ (pull m Λ).map ((lshCell Λ j sZ sU j wj).app F) := by
  have ha : 𝟙 U ≫ sU = sU ≫ 𝟙 U := by rw [Category.id_comp, Category.comp_id]
  have K := cubeJ_gen (Λ := Λ) j jb j jb (𝟙 U) m wm sU sZb wjb sU sZ wj (𝟙 U) m wm ha wq.symm F
  rw [pc'_zigzag (𝟙 U) sU sU (𝟙 U) (𝟙 U ≫ sU) sU (Category.id_comp sU) rfl ha (Category.id_comp sU).symm
    (Category.comp_id sU).symm F, pc'_unit_zigzag sU F] at K
  have K2 := (lsh jb Λ).map ((pullIdIso Λ U).inv.app ((pull sU Λ).obj F) :
      (pull sU Λ).obj F ⟶ (pull (𝟙 U) Λ).obj ((pull sU Λ).obj F)) ≫= K =≫
    (pullCompIso' Λ m sZ (m ≫ sZ) rfl).hom.app ((lsh j Λ).obj F)
  simp only [Category.assoc] at K2
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app] at K2
  erw [Category.comp_id] at K2
  have nat := (lshCell Λ jb sZb sU jb wjb).naturality (X := F) (Y := (pull (𝟙 U) Λ).obj F)
    ((pullIdIso Λ U).inv.app F)
  rw [Functor.comp_map, Functor.comp_map] at nat
  rw [sqQ_hom_app_pc', pc'_zigzag sZb m m sZ (sZb ≫ m) (m ≫ sZ) wq rfl wq wq.symm rfl ((lsh j Λ).obj F),
    CategoryTheory.Functor.map_comp, Category.assoc, ← reassoc_of% nat]
  exact K2

end LshFace

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkL =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step L in hom form)

`okLshFace`: the lsh face of `openKeyIso` with the `pullLshSq` / `pullIdIso` pieces in the direction used by
`openKeyIso_hom_eq`, and the σ-isos `T`, `TP` given by their inverses (`trJ_inv_eq`). From `okCellJ` by
inverting the square (`sq_inv_flip`, pure category theory).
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

section LshFaceHom

variable {U Z Zb : Scheme.{u}} {j : U ⟶ Z} {jb : U ⟶ Zb} [Etale j] [Etale jb] {m : Zb ⟶ Z}
  (sq : IsPullback (𝟙 U) jb j m) {sU : U ⟶ U} {sZ : Z ⟶ Z} {sZb : Zb ⟶ Zb}
  {wj : sU ≫ j = j ≫ sZ} {wjb : sU ≫ jb = jb ≫ sZb} (wq : sZb ≫ m = m ≫ sZ)
  (T : lsh jb Λ ⋙ pull sZb Λ ≅ pull sU Λ ⋙ lsh jb Λ) (hT : T.inv = lshCell Λ jb sZb sU jb wjb)
  (TP : lsh j Λ ⋙ pull sZ Λ ≅ pull sU Λ ⋙ lsh j Λ) (hTP : TP.inv = lshCell Λ j sZ sU j wj)

include hT hTP in
/-- **The lsh face of `openKeyIso`, hom form** (generic). -/
theorem okLshFace (F : EtSh Λ U) :
    (pull sZb Λ).map ((pullLshSq sq F).hom ≫ (lsh jb Λ).map ((pullIdIso Λ U).hom.app F)) ≫ T.hom.app F =
      (sqQ m m sZ sZb wq).hom.app ((lsh j Λ).obj F) ≫ (pull m Λ).map (TP.hom.app F) ≫
        (pullLshSq sq ((pull sU Λ).obj F)).hom ≫
          (lsh jb Λ).map ((pullIdIso Λ U).hom.app ((pull sU Λ).obj F)) := by
  have K := okCellJ (Λ := Λ) j jb m sq.w sU sZ sZb wj wjb wq F
  rw [← hT, ← pullLshSq_inv_eq sq F, ← pullLshSq_inv_eq sq ((pull sU Λ).obj F), ← hTP] at K
  refine sq_inv_flip _ _ _ _ _ _ _ _ _ _ _ (T.hom_inv_id_app F) ?_ ?_ (Iso.inv_hom_id _) ?_ K
  · rw [← CategoryTheory.Functor.map_comp, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
  · rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    rfl
  · rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
    exact (pull m Λ).map_id _

end LshFaceHom

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PrSqT =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step C-c): `pullRDerSq` is a base change morphism

**`pullRDerSq_hom_eq`**: for a pullback square `sq : IsPullback a b f g` (`g` étale), EtLeray's
`pullRDerSq sq q Y : g^* R^q f_* Y ≅ R^q b_* a^* Y` is the degree-`q` base change morphism
`bcMorSq (a, g, f, b)`. Route: `prsq_stepA` (restriction part = `bcMorSq (snd, g, f, fst)`), `rdp_eq`,
`bcMorGen_isoTail` (iso tail along `e = sq.flip.isoPullback.hom`), `bcMorGen_transport` with the cell
identity `prsq_cell` (sections, `ppsq_sec_gen`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section TailGen

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

end TailGen

section PrSq

variable {P X V W : Scheme.{u}} {f : P ⟶ X} {g : V ⟶ X} [Etale g] {a : W ⟶ P} {b : W ⟶ V}

/-- **`pullRDerSq` is the degree-`q` base change morphism of its square.** The cells, the unit and the cast
isos are first made variables (`obtain`), and every definition is opened through the `_eqV` lemmas of PrSqU, so
the kernel never evaluates a concrete piece (measured: 158 s -> see NOTES s32). -/
theorem pullRDerSq_hom_eq (sq : IsPullback a b f g) (q : ℕ) (Y : EtSh Λ P) :
    (pullRDerSq sq q Y).hom = bcMorSq Λ a g f b sq.w.symm q Y := by
  obtain ⟨Tβ, hTβ⟩ : ∃ T, T = bcCell Λ (pullback.snd g f) g f (pullback.fst g f) pullback.condition :=
    ⟨_, rfl⟩
  obtain ⟨Tβ₂, hTβ₂⟩ : ∃ T, T = bcCell Λ a g f b sq.w.symm := ⟨_, rfl⟩
  obtain ⟨Tη, hTη⟩ : ∃ T, T = (pullAdj sq.flip.isoPullback.hom Λ).unit := ⟨_, rfl⟩
  obtain ⟨TP, hTP⟩ : ∃ T, T = pushCompIso Λ sq.flip.isoPullback.hom (pullback.fst g f) := ⟨_, rfl⟩
  obtain ⟨TC, hTC⟩ : ∃ T, T = EtLeray.pushCongr (Λ := Λ) sq.flip.isoPullback_hom_fst := ⟨_, rfl⟩
  obtain ⟨TD, hTD⟩ : ∃ T, T = pullCompIso Λ sq.flip.isoPullback.hom (pullback.snd g f) := ⟨_, rfl⟩
  obtain ⟨TE, hTE⟩ : ∃ T, T = pullCongr Λ sq.flip.isoPullback_hom_snd := ⟨_, rfl⟩
  rw [pullRDerSq_eq' sq q Y, ← hTD, ← hTE]
  simp only [Iso.trans_hom]
  rw [Iso.app_hom, ← Category.assoc, prsq_stepA g f q Y, Functor.mapIso_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.symm_hom, Iso.app_inv,
    pushPullIso_invV sq.flip.isoPullback.hom _ Tη hTη, Iso.trans_hom, Iso.app_hom,
    Iso.app_hom, Iso.symm_hom, Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp,
    rdp_eqV sq.flip.isoPullback.hom (pullback.fst g f) b sq.flip.isoPullback_hom_fst q _ TP hTP TC hTC,
    bcMorSq_eqV (pullback.snd g f) g f (pullback.fst g f) pullback.condition q Y Tβ hTβ,
    bcMorSq_eqV a g f b sq.w.symm q Y Tβ₂ hTβ₂]
  rw [← reassoc_of% (bcMorGen_isoTail _ _ _ _ _ _ _ _ _ _ (tailβ _ _ _) (tailβ_app _ _ _) q Y),
    ← NatTrans.comp_app]
  refine (bcMorGen_transport (push f Λ) (push b Λ) _ Tβ₂ _ (𝟙 (pull g Λ)) ?_ q Y).symm.trans ?_
  · intro M
    rw [NatTrans.id_app, Category.id_comp, tailβ_app, NatTrans.comp_app, Iso.trans_hom, NatTrans.comp_app]
    simp only [Category.assoc]
    symm
    refine pull_hom_ext g (fun V x => ?_)
    refine Eq.trans ?_ (bcCell_pbSecN a g f b sq.w.symm M _ (by rw [hTβ₂]) x).symm
    exact ppsq_sec_gen _ _ _ M _ sq.flip.isoPullback_hom_fst _ sq.w.symm _
      (fun V x => bcCell_pbSecN _ _ _ _ _ M _ (by rw [hTβ]) x)
      _ (by subst hTη; exact fun _ _ => rfl)
      _ (by subst hTP; exact pushCompIso_hom_sec _ _ _)
      _ (by subst hTC; exact pushCongr_hom_sec sq.flip.isoPullback_hom_fst _)
      _ (by subst hTD; exact fun a' x => pullCompIso_inv_pbSec _ _ a' x)
      _ (by subst hTE; exact fun a' x => pullCongr_pbSec _ a' x) V x
  · rw [NatTrans.id_app, Category.id_comp]

end PrSq

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkI =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step 4): the inner face of `openKeyIso`

Generic in five schemes: `U` (with `σ = sU`), `Z` (`sZ`), `Zb` (`sZb`), `A` (`sA`), `Pb` (`sPb`), the étale
`j : U ⟶ Z`, `jb : U ⟶ Zb`, the pullback square `sq : (𝟙, jb, j, m)`, the closed maps `iZ : Z ⟶ A`, `iY : Zb ⟶ Pb`
and `jA : Pb ⟶ A` with `wβ : iY ≫ jA = m ≫ iZ`. **`okInner`**: the push-part of `openKeyIso` intertwines the
σ-cells; from `okCell` (push part) and `okLshFace` (lsh part) by naturality of the base change cells.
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

section Inner

variable {U Z Zb A Pb : Scheme.{u}} {j : U ⟶ Z} {jb : U ⟶ Zb} [Etale j] [Etale jb] {m : Zb ⟶ Z}
  {iZ : Z ⟶ A} {iY : Zb ⟶ Pb} {jA : Pb ⟶ A}
  (sq : IsPullback (𝟙 U) jb j m) {sU : U ⟶ U} {sZ : Z ⟶ Z} {sZb : Zb ⟶ Zb} {sA : A ⟶ A} {sPb : Pb ⟶ Pb}
  {wj : sU ≫ j = j ≫ sZ} {wjb : sU ≫ jb = jb ≫ sZb} (wq : sZb ≫ m = m ≫ sZ)
  (wβ : iY ≫ jA = m ≫ iZ) (wγ : iZ ≫ sA = sZ ≫ iZ) (wγ' : iY ≫ sPb = sZb ≫ iY) (wd : sPb ≫ jA = jA ≫ sA)
  (T : lsh jb Λ ⋙ pull sZb Λ ≅ pull sU Λ ⋙ lsh jb Λ) (hT : T.inv = lshCell Λ jb sZb sU jb wjb)
  (TP : lsh j Λ ⋙ pull sZ Λ ≅ pull sU Λ ⋙ lsh j Λ) (hTP : TP.inv = lshCell Λ j sZ sU j wj)

include wq hT hTP in
/-- **The inner face of `openKeyIso`** (generic). -/
theorem okInner (F : EtSh Λ U) :
    (pull sPb Λ).map ((bcCell Λ m jA iZ iY wβ).app ((lsh j Λ).obj F) ≫
        (push iY Λ).map ((pullLshSq sq F).hom ≫ (lsh jb Λ).map ((pullIdIso Λ U).hom.app F))) ≫
      (bcCell Λ sZb sPb iY iY wγ').app ((lsh jb Λ).obj F) ≫ (push iY Λ).map (T.hom.app F) =
    (sqQ jA jA sA sPb wd).hom.app ((push iZ Λ).obj ((lsh j Λ).obj F)) ≫
      (pull jA Λ).map ((bcCell Λ sZ sA iZ iZ wγ).app ((lsh j Λ).obj F) ≫ (push iZ Λ).map (TP.hom.app F)) ≫
      (bcCell Λ m jA iZ iY wβ).app ((lsh j Λ).obj ((pull sU Λ).obj F)) ≫
      (push iY Λ).map ((pullLshSq sq ((pull sU Λ).obj F)).hom ≫
        (lsh jb Λ).map ((pullIdIso Λ U).hom.app ((pull sU Λ).obj F))) := by
  have L := okLshFace (Λ := Λ) sq wq T hT TP hTP F
  have P := okCell (Λ := Λ) wβ wβ wγ wγ' wd wq ((lsh j Λ).obj F)
  have nγ := (bcCell Λ sZb sPb iY iY wγ').naturality (X := (pull m Λ).obj ((lsh j Λ).obj F))
    (Y := (lsh jb Λ).obj F) ((pullLshSq sq F).hom ≫ (lsh jb Λ).map ((pullIdIso Λ U).hom.app F))
  rw [Functor.comp_map, Functor.comp_map] at nγ
  have nβ := (bcCell Λ m jA iZ iY wβ).naturality (X := (pull sZ Λ).obj ((lsh j Λ).obj F))
    (Y := (lsh j Λ).obj ((pull sU Λ).obj F)) (TP.hom.app F)
  rw [Functor.comp_map, Functor.comp_map] at nβ
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp (pull jA Λ), Category.assoc,
    Category.assoc, reassoc_of% nγ, reassoc_of% nβ, reassoc_of% P, ← (push iY Λ).map_comp,
    ← (push iY Λ).map_comp, ← (push iY Λ).map_comp, L]

end Inner

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkF =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in aligned formula form

Pullback-typed aliases of the base-change / product σ-data (`bcSP`, `bcSZ`, `prSZ`, `bcSP_hi`, `bcSP_hf`) and
**`okFaceC_al`**: `okOuter` fed with `okInner` (via the `sqQ` object bridge). Every `R.map` in the statement
carries `okOuter`'s binder objects (`(X := ..) (Y := ..)`, raw morphisms elaborated by `(e :)`), so all
junctions under the derived functors are syntactic (kernel check < 0.1 s; kb/lean_kernel_rderived_mismatch.md s36).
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

section Aligned

end Aligned

section FaceC

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)
  {sA : pullback c0.fbar (d.i ≫ d.fbar) ⟶ pullback c0.fbar (d.i ≫ d.fbar)}
  (wg : pullback.snd c0.fbar (d.i ≫ d.fbar) ≫ dd.eZ.hom = sA ≫ pullback.snd c0.fbar (d.i ≫ d.fbar))
  (wP : iP c0 d ≫ sA = prSZ c0 d d0 dd hB ≫ iP c0 d)
  (wc : bcSP c0 d0 dd.eX hg ≫ mapJ d c0.fbar = mapJ d c0.fbar ≫ sA)
  (wq : bcSZ c0 d0 dd.eX hg ≫ mapJ d (c0.i ≫ c0.fbar) = mapJ d (c0.i ≫ c0.fbar) ≫ prSZ c0 d d0 dd hB)

include wc wq in
/-- **Face C, aligned formula form**: every `R.map` carries the implicit objects of `okOuter`'s binders. -/
theorem okFaceC_al (q : ℕ) (F : EtSh Λ (pullback f0 g))
    (T : lsh (bcJ c0 (g := g)) Λ ⋙ pull (bcSZ c0 d0 dd.eX hg) Λ ≅
      pull (cptIsoBC d0 dd.eX hg).eX.hom Λ ⋙ lsh (bcJ c0 (g := g)) Λ)
    (hT : T.inv = lshCell Λ (bcJ c0 (g := g)) (bcSZ c0 d0 dd.eX hg) (cptIsoBC d0 dd.eX hg).eX.hom
      (bcJ c0 (g := g)) (cptIsoBC d0 dd.eX hg).hj.symm)
    (TP : lsh (prodJ c0 d) Λ ⋙ pull (prSZ c0 d d0 dd hB) Λ ≅
      pull (cptIsoBC d0 dd.eX hg).eX.hom Λ ⋙ lsh (prodJ c0 d) Λ)
    (hTP : TP.inv = lshCell Λ (prodJ c0 d) (prSZ c0 d d0 dd hB) (cptIsoBC d0 dd.eX hg).eX.hom
      (prodJ c0 d) (cptIsoProd d0 dd hB).hj.symm) :
    (pull dd.eX.hom Λ).map
        (bcMorSq Λ (mapJ d c0.fbar) d.j (pullback.snd c0.fbar (d.i ≫ d.fbar)) (pullback.snd c0.fbar g)
            (lsqP c0 d).w.symm q (midSh c0 d F) ≫
          ((push (pullback.snd c0.fbar g) Λ).rightDerived q).map (X := ((pull (mapJ d c0.fbar) Λ).obj (midSh c0 d F))) (Y := ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj F)))
            ((bcCell Λ (mapJ d (c0.i ≫ c0.fbar)) (mapJ d c0.fbar) (iP c0 d) (bcI c0 (g := g))
              (lsqZ c0 d).w.symm).app ((lsh (prodJ c0 d) Λ).obj F) ≫
            (push (bcI c0 (g := g)) Λ).map ((pullLshSq (lsqX c0 d) F).hom ≫
              (lsh (bcJ c0 (g := g)) Λ).map ((pullIdIso Λ _).hom.app F)) :)) ≫
      bcMorSq Λ (bcSP c0 d0 dd.eX hg) dd.eX.hom (pullback.snd c0.fbar g) (pullback.snd c0.fbar g)
          (bcSP_hf c0 d0 dd.eX hg) q ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj F)) ≫
        ((push (pullback.snd c0.fbar g) Λ).rightDerived q).map (X := (pull (bcSP c0 d0 dd.eX hg) Λ).obj ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj F))) (Y := ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))))
          ((bcCell Λ (bcSZ c0 d0 dd.eX hg) (bcSP c0 d0 dd.eX hg) (bcI c0 (g := g)) (bcI c0 (g := g))
              (bcSP_hi c0 d0 dd.eX hg)).app ((lsh (bcJ c0 (g := g)) Λ).obj F) ≫
            (push (bcI c0 (g := g)) Λ).map (T.hom.app F) :) =
      (sqQ d.j d.j dd.eZ.hom dd.eX.hom dd.hj.symm).hom.app (((push (pullback.snd c0.fbar (d.i ≫ d.fbar)) Λ).rightDerived q).obj (midSh c0 d F)) ≫
        (pull d.j Λ).map (bcMorSq Λ sA dd.eZ.hom (pullback.snd c0.fbar (d.i ≫ d.fbar))
            (pullback.snd c0.fbar (d.i ≫ d.fbar)) wg q (midSh c0 d F) ≫
          ((push (pullback.snd c0.fbar (d.i ≫ d.fbar)) Λ).rightDerived q).map (X := (pull sA Λ).obj (midSh c0 d F)) (Y := midSh c0 d ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
            ((bcCell Λ (prSZ c0 d d0 dd hB) sA (iP c0 d) (iP c0 d) wP).app ((lsh (prodJ c0 d) Λ).obj F) ≫
              (push (iP c0 d) Λ).map (TP.hom.app F) :)) ≫
        bcMorSq Λ (mapJ d c0.fbar) d.j (pullback.snd c0.fbar (d.i ≫ d.fbar)) (pullback.snd c0.fbar g)
            (lsqP c0 d).w.symm q (midSh c0 d ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)) ≫
          ((push (pullback.snd c0.fbar g) Λ).rightDerived q).map (X := ((pull (mapJ d c0.fbar) Λ).obj (midSh c0 d ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))) (Y := ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))))
            ((bcCell Λ (mapJ d (c0.i ≫ c0.fbar)) (mapJ d c0.fbar) (iP c0 d) (bcI c0 (g := g))
              (lsqZ c0 d).w.symm).app ((lsh (prodJ c0 d) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)) ≫
            (push (bcI c0 (g := g)) Λ).map ((pullLshSq (lsqX c0 d) ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)).hom ≫
              (lsh (bcJ c0 (g := g)) Λ).map ((pullIdIso Λ _).hom.app ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))) :) := by
  have hin0 := okInner (lsqX c0 d) wq (lsqZ c0 d).w.symm wP (bcSP_hi c0 d0 dd.eX hg) wc T hT TP hTP F
  have hM2 : (sqQ (mapJ d c0.fbar) (mapJ d c0.fbar) sA (bcSP c0 d0 dd.eX hg) wc).hom.app
      ((push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)) =
      (sqQ (mapJ d c0.fbar) (mapJ d c0.fbar) sA (bcSP c0 d0 dd.eX hg) wc).hom.app (midSh c0 d F) :=
    eq_of_heq (congr_arg_heq (fun X =>
      (sqQ (mapJ d c0.fbar) (mapJ d c0.fbar) sA (bcSP c0 d0 dd.eX hg) wc).hom.app X) rfl)
  rw [hM2] at hin0
  exact okOuter (M := midSh c0 d F) (M' := midSh c0 d ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)) (E := ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj F))) (E' := ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))) (sY := dd.eX.hom)
    (lsqP c0 d).w.symm wg (bcSP_hf c0 d0 dd.eX hg) dd.hj.symm wc q
    ((bcCell Λ (mapJ d (c0.i ≫ c0.fbar)) (mapJ d c0.fbar) (iP c0 d) (bcI c0 (g := g))
              (lsqZ c0 d).w.symm).app ((lsh (prodJ c0 d) Λ).obj F) ≫
            (push (bcI c0 (g := g)) Λ).map ((pullLshSq (lsqX c0 d) F).hom ≫
              (lsh (bcJ c0 (g := g)) Λ).map ((pullIdIso Λ _).hom.app F)) :)
    ((bcCell Λ (mapJ d (c0.i ≫ c0.fbar)) (mapJ d c0.fbar) (iP c0 d) (bcI c0 (g := g))
              (lsqZ c0 d).w.symm).app ((lsh (prodJ c0 d) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)) ≫
            (push (bcI c0 (g := g)) Λ).map ((pullLshSq (lsqX c0 d) ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)).hom ≫
              (lsh (bcJ c0 (g := g)) Λ).map ((pullIdIso Λ _).hom.app ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))) :)
    ((bcCell Λ (prSZ c0 d d0 dd hB) sA (iP c0 d) (iP c0 d) wP).app ((lsh (prodJ c0 d) Λ).obj F) ≫
              (push (iP c0 d) Λ).map (TP.hom.app F) :)
    ((bcCell Λ (bcSZ c0 d0 dd.eX hg) (bcSP c0 d0 dd.eX hg) (bcI c0 (g := g)) (bcI c0 (g := g))
              (bcSP_hi c0 d0 dd.eX hg)).app ((lsh (bcJ c0 (g := g)) Λ).obj F) ≫
            (push (bcI c0 (g := g)) Λ).map (T.hom.app F) :) hin0

end FaceC

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkA =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C): `openKeyIso` in cell form

* **`openKeyIso_hom_eq`**: `(openKeyIso c0 d q F).hom = bcMorSq (lsqP) q N' ≫ R^q.map (bcCell (lsqZ) ≫
  bcI_*((pullLshSq lsqX F).hom ≫ bcJ_!(pullIdIso.hom)))`, from C-b (`pullPushSq_hom_eq`) and C-c
  (`pullRDerSq_hom_eq`).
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

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

theorem openKeyIso_hom_eq (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    (openKeyIso c0 d q F).hom =
      bcMorSq Λ (mapJ d c0.fbar) d.j (pullback.snd c0.fbar (d.i ≫ d.fbar)) (pullback.snd c0.fbar g)
          (lsqP c0 d).w.symm q (midSh c0 d F) ≫
        ((push (pullback.snd c0.fbar g) Λ).rightDerived q).map
          ((bcCell Λ (mapJ d (c0.i ≫ c0.fbar)) (mapJ d c0.fbar) (iP c0 d) (bcI c0 (g := g))
              (lsqZ c0 d).w.symm).app ((lsh (prodJ c0 d) Λ).obj F) ≫
            (push (bcI c0 (g := g)) Λ).map ((pullLshSq (lsqX c0 d) F).hom ≫
              (lsh (bcJ c0 (g := g)) Λ).map ((pullIdIso Λ _).hom.app F))) := by
  rw [openKeyIso_eq', Iso.trans_hom, pullRDerSq_hom_eq, Functor.mapIso_hom, Iso.trans_hom,
    pullPushSq_hom_eq, Functor.mapIso_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkK =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C bridges): `cptTr` and `openKeyIso` in aligned HEq form

* generic HEq congruences `comp_heq_gen`, `map_heq_gen2`, `app_heq_gen` (subst/cases proofs);
* **`cptTr_heq_gen`**: for `c : Cpt f`, `d : CptIso c c` and HEq-equal names for their fields,
  `(cptTr d).hom.app F` is HEq to `bcMorSq ≫ R^q.map (X := ..) (Y := ..) (bcCell.app ≫ i_*(T F))`;
* **`cptTr_bc_heq`**: its instance at `cptIsoBC d0 eY hg` in the `bcSP/bcSZ/bcI/bcJ/pullback.snd` names of
  `okFaceC_al`;
* **`okA_heq`**: `openKeyIso` in the aligned form of `okFaceC_al` (`R^q.map` with `okOuter`'s binder objects).
Every `rfl`/`HEq.rfl` congruence argument is `(by exact ..)` so it is elaborated after the expected type fixes all
implicit arguments (kb/lean_kernel_rderived_mismatch.md, addendum s37).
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

section Gen

end Gen

variable {Λ : Type u} [CommRing Λ]

section GenB2

end GenB2

section BC

end BC

section OpenKey

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **`openKeyIso` in aligned HEq form**: the `R^q.map` carries `okOuter`'s binder objects. -/
theorem okA_heq (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    HEq (openKeyIso c0 d q F).hom
      (bcMorSq Λ (mapJ d c0.fbar) d.j (pullback.snd c0.fbar (d.i ≫ d.fbar)) (pullback.snd c0.fbar g)
          (lsqP c0 d).w.symm q (midSh c0 d F) ≫
        ((push (pullback.snd c0.fbar g) Λ).rightDerived q).map (X := ((pull (mapJ d c0.fbar) Λ).obj (midSh c0 d F))) (Y := ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj F)))
          ((bcCell Λ (mapJ d (c0.i ≫ c0.fbar)) (mapJ d c0.fbar) (iP c0 d) (bcI c0 (g := g))
              (lsqZ c0 d).w.symm).app ((lsh (prodJ c0 d) Λ).obj F) ≫
            (push (bcI c0 (g := g)) Λ).map ((pullLshSq (lsqX c0 d) F).hom ≫
              (lsh (bcJ c0 (g := g)) Λ).map ((pullIdIso Λ _).hom.app F)) :)) :=
  (heq_of_eq (openKeyIso_hom_eq c0 d q F)).trans
    (comp_heq_gen _ _ _ _ (by exact rfl) (by exact rfl) (by exact rfl) (by exact HEq.rfl)
      (map_heq_gen2 _ _ (by exact rfl) _ _ (by exact rfl) (by exact rfl) (by exact HEq.rfl)))

end OpenKey

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArHT =====
section

/-!
# S4-EtArith-A, part P5e (step E1a): `hcTr` against `trE`

**`hcTr_eq_trE`**: `hcTr d Λ G n x = Hmap Λ (cut comparison) n (trE d (cut Λ Set.univ G) n x)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section T

end T

section ArHT

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- The iso step of `hcTr` against that of `trE` on the cut sheaf (`cutTrIso_eq`). -/
theorem hcTr_hI (G : EtSh Λ X) (n : ℕ) (b : H Λ ((pull d.eP.hom Λ).obj ((c.ext Λ).obj (cut Λ Set.univ G))) n) :
    Hiso Λ (cutTrIso d Λ G) n b = Hmap Λ ((c.ext Λ).map ((pull d.eX.hom Λ).map (cutUnivIso G).hom ≫
      (cutUnivIso ((pull d.eX.hom Λ).obj G)).inv)) n (Hiso Λ (extTrApp d Λ (cut Λ Set.univ G)) n b) := by
  rw [cutTrIso_eq, Hiso_eq_Hmap, Hiso_eq_Hmap, Iso.trans_hom, ← Hmap_Hmap]
  rfl

end ArHT

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArHU =====
section

/-!
# S4-EtArith-A, part P5e (step E1): `arithHc` in `ext` form

**`hcUniv_arithHc`**: `hcUnivExtEquiv c A.G n (arithHc d A n x) = arithE d A n (hcUnivExtEquiv c A.G n x)`
(the arithmetic Frobenius on `H^n_c(X, A)` is `arithE` on `H^n(P, c.ext A)` under `hcUnivExtEquiv`): a term-mode
`calc` through `Hmap` of morphisms (`hcTr_eq_trE`, `hcUniv_hcIso`, `Hmap_Hmap`, `trE_natural`, `hcUniv_mor`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section ArHU

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- `hcUnivExtEquiv ∘ hcIso` is one `Hmap`. -/
theorem hcUniv_hcIso {G G' : EtSh Λ X} (e : G ≅ G') (n : ℕ) (z : c.Hc Λ Set.univ G n) :
    hcUnivExtEquiv c G' n (hcIso Λ c e n z) = Hmap Λ ((c.ext Λ).map ((cutUnivIso G).hom ≫ e.hom)) n z := by
  rw [hcUnivExtEquiv, hcIso, Hiso_eq_Hmap, Hiso_eq_Hmap, Hmap_Hmap]
  congr 1
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, ← Functor.map_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end ArHU

end RamanujanPetersson.EtArithA

end

end


