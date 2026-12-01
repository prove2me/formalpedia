-- Prove2me | Definitions.hex_4c.hex_91.Def_RPLib_FX_EtArithA_006
-- name    : RPLib_FX_EtArithA_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:15:46.728072+00:00
-- url     : https://prove2.me/theorems/4c91fe38-2d91-55be-8c5e-9c9287e3bace
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 006
-- statement:
--   File 006 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_A_O2TB2a`: S4-EtPBC-A, L3b (TB2a): section calculus for base change
--   * `S4.Def_RP_EtArith_A_Weil`: S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`
--   * `S4.Def_RP_EtArith_A_PasteH`: Horizontal pasting of base change cells and vertical pasting of extension-by-zero cells
--   * `S4.Def_RP_EtArith_A_TrJ`: The lsh half of `extTr` is the extension-by-zero base change cell
--   * `S4.Def_RP_EtArith_A_PpSq`: S4-EtArith-A, part KEY-SIGMA (face C, closed piece): `pullPushSq` is a base change cell
--   * `S4.Def_RP_EtArith_A_PlSq`: S4-EtArith-A, part KEY-SIGMA (face C, open piece, conjugates): the cell `plsqN`
--   * `S4.Def_RP_EtArith_A_OkO`: S4-EtArith-A, part KEY-SIGMA (face C, step 3): the outer face of `openKeyIso`
--   * `S4.Def_RP_EtArith_A_OkK`: S4-EtArith-A, part KEY-SIGMA (face C bridges): `cptTr` and `openKeyIso` in aligned HEq form
--   * `S4.Def_RP_EtArith_A_KsSigA`: S4-EtArith-A, part KEY-SIGMA: helpers for the σ-square of `keyIso`
--   * `S4.Def_RP_EtArith_A_LshCo`: S4-EtArith-A, part KEY-SIGMA (face B): the counit of `j_! ⊣ j^*` under an isomorphism square
--   * `S4.Def_RP_EtArith_A_KsCon`: S4-EtArith-A, part KEY-SIGMA: the concrete σ-square of `keyIso` in `extTr` form
--   * `S4.Def_RP_EtArith_A_KnOpA`: S4-EtArith-A, part P5d (2a/3): the data `knOpTh`, `knOpO` of `openNat_gen'` for `openKeyIso`
--   * `S4.Def_RP_EtLeray_TrD`: S4-EtLeray, part 26: `rowEquiv` and `lerayRowEquiv` under transport
--   * `S4.Def_RP_EtArith_A_LerB`: S4-EtArith-A, part P5b(ii): the Leray transport in the `bcMorGen` calculus
--   * `S4.Def_RP_EtArith_A_LerC`: S4-EtArith-A, part P5b(iii): the Leray transport with unit maps (generic)
--   * `S4.Def_RP_EtArith_A_LerD`: S4-EtArith-A, part P5b(iv): `lerayPushEquiv` along an isomorphism square
--   * `S4.Def_RP_EtArith_A_LerN`: S4-EtArith-A, part P5e (step E2): `lerayPushEquiv` is natural in `N`
--   * `S4.Def_RP_EtArith_A_ArAw`: S4-EtArith-A, part P5-FROB (step E5a): `Hiso` in `Ext` form
--   * `S4.Def_RP_EtArith_A_ArHU`: S4-EtArith-A, part P5e (step E1): `arithHc` in `ext` form
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_e2.hex_06.Def_RPLib_FX_EtArithA_003
import Definitions.hex_95.hex_89.Def_RPLib_FX_EtArithA_004

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 006

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_A_O2TB2a`: S4-EtPBC-A, L3b (TB2a): section calculus for base change
* `S4.Def_RP_EtArith_A_Weil`: S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`
* `S4.Def_RP_EtArith_A_PasteH`: Horizontal pasting of base change cells and vertical pasting of extension-by-zero cells
* `S4.Def_RP_EtArith_A_TrJ`: The lsh half of `extTr` is the extension-by-zero base change cell
* `S4.Def_RP_EtArith_A_PpSq`: S4-EtArith-A, part KEY-SIGMA (face C, closed piece): `pullPushSq` is a base change cell
* `S4.Def_RP_EtArith_A_PlSq`: S4-EtArith-A, part KEY-SIGMA (face C, open piece, conjugates): the cell `plsqN`
* `S4.Def_RP_EtArith_A_OkO`: S4-EtArith-A, part KEY-SIGMA (face C, step 3): the outer face of `openKeyIso`
* `S4.Def_RP_EtArith_A_OkK`: S4-EtArith-A, part KEY-SIGMA (face C bridges): `cptTr` and `openKeyIso` in aligned HEq form
* `S4.Def_RP_EtArith_A_KsSigA`: S4-EtArith-A, part KEY-SIGMA: helpers for the σ-square of `keyIso`
* `S4.Def_RP_EtArith_A_LshCo`: S4-EtArith-A, part KEY-SIGMA (face B): the counit of `j_! ⊣ j^*` under an isomorphism square
* `S4.Def_RP_EtArith_A_KsCon`: S4-EtArith-A, part KEY-SIGMA: the concrete σ-square of `keyIso` in `extTr` form
* `S4.Def_RP_EtArith_A_KnOpA`: S4-EtArith-A, part P5d (2a/3): the data `knOpTh`, `knOpO` of `openNat_gen'` for `openKeyIso`
* `S4.Def_RP_EtLeray_TrD`: S4-EtLeray, part 26: `rowEquiv` and `lerayRowEquiv` under transport
* `S4.Def_RP_EtArith_A_LerB`: S4-EtArith-A, part P5b(ii): the Leray transport in the `bcMorGen` calculus
* `S4.Def_RP_EtArith_A_LerC`: S4-EtArith-A, part P5b(iii): the Leray transport with unit maps (generic)
* `S4.Def_RP_EtArith_A_LerD`: S4-EtArith-A, part P5b(iv): `lerayPushEquiv` along an isomorphism square
* `S4.Def_RP_EtArith_A_LerN`: S4-EtArith-A, part P5e (step E2): `lerayPushEquiv` is natural in `N`
* `S4.Def_RP_EtArith_A_ArAw`: S4-EtArith-A, part P5-FROB (step E5a): `Hiso` in `Ext` form
* `S4.Def_RP_EtArith_A_ArHU`: S4-EtArith-A, part P5e (step E1): `arithHc` in `ext` form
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

theorem pullCompIso_inv_pbSec {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y) {F : EtSh Λ Y} {V : Y.Etale}
    {Z : W.Etale} (a : Z ⟶ (etPull g).obj ((etPull f).obj V)) (x : F.obj.obj (op V)) :
    (((pullCompIso Λ g f).inv.app F).hom.app (op Z)).hom
        ((((pull g Λ).obj ((pull f Λ).obj F)).obj.map a.op).hom (pbSec g (pbSec f x))) =
      ((((pull (g ≫ f) Λ).obj F).obj.map (a ≫ (etPullCompIso g f).inv.app V).op).hom (pbSec (g ≫ f) x)) := by
  have h := pullCompIso_hom_pbSec (Λ := Λ) g f (F := F) (a ≫ (etPullCompIso g f).inv.app V) x
  have hc : a ≫ (etPullCompIso g f).inv.app V ≫ (etPullCompIso g f).hom.app V = a := by
    rw [Iso.inv_hom_id_app]
    exact Category.comp_id a
  rw [Category.assoc, hc] at h
  rw [← h]
  exact sh_hom_inv_apply ((pullCompIso Λ g f).app F) _ _

end TB2

section TB2o

/-! Op-form section calculus: restriction maps are op-morphisms `a : op T ⟶ op Z` that are passed through
unchanged, so consecutive steps meet in syntactically equal terms (this keeps kernel checks cheap). -/

end TB2o

end RamanujanPetersson.EtPBC.EtMV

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

variable {Λ}

section Pull

end Pull

section Const

end Const

section Rshriek

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- **The geometric Frobenius on `H^n_c(X, G)`**: `frob := arith⁻¹` (Def_RP_Kummer_Frob, review R4). -/
def frobHc (W : WeilSh Λ d.eX) (n : ℕ) : c.Hc Λ Set.univ W.G n ≃+ c.Hc Λ Set.univ W.G n :=
  (arithHc d W n).symm

end Rshriek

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

section PasteH

end PasteH

section LshPaste

variable {U Z U' Z' U'' Z'' : Scheme.{u}} (j : U ⟶ Z) (j' : U' ⟶ Z') (j'' : U'' ⟶ Z'')
  [Etale j] [Etale j'] [Etale j'']
  (a1 : U' ⟶ U) (b1 : Z' ⟶ Z) (w1 : a1 ≫ j = j' ≫ b1)
  (a2 : U'' ⟶ U') (b2 : Z'' ⟶ Z') (w2 : a2 ≫ j' = j'' ≫ b2)
  (a : U'' ⟶ U) (b : Z'' ⟶ Z) (ha : a = a2 ≫ a1) (hb : b = b2 ≫ b1) (w : a ≫ j = j'' ≫ b)

/-- **Vertical pasting of extension-by-zero cells** (natural transformation form). -/
theorem lshPaste_nt :
    Functor.whiskerRight (pullCompIso' Λ a2 a1 a ha).hom (lsh j'' Λ) ≫
      (Functor.associator (pull a1 Λ) (pull a2 Λ) (lsh j'' Λ)).hom ≫
      Functor.whiskerLeft (pull a1 Λ) (lshCell Λ j' b2 a2 j'' w2) ≫
      (Functor.associator (pull a1 Λ) (lsh j' Λ) (pull b2 Λ)).inv ≫
      Functor.whiskerRight (lshCell Λ j b1 a1 j' w1) (pull b2 Λ) ≫
      (Functor.associator (lsh j Λ) (pull b1 Λ) (pull b2 Λ)).hom =
    lshCell Λ j b a j'' w ≫ Functor.whiskerLeft (lsh j Λ) (pullCompIso' Λ b2 b1 b hb).hom := by
  apply (conjugateEquiv ((lshPullAdj j Λ).comp ((pullAdj b1 Λ).comp (pullAdj b2 Λ)))
    ((pullAdj a Λ).comp (lshPullAdj j'' Λ))).injective
  have hL : conjugateEquiv ((lshPullAdj j Λ).comp ((pullAdj b1 Λ).comp (pullAdj b2 Λ)))
      ((pullAdj a Λ).comp (lshPullAdj j'' Λ))
      (Functor.whiskerRight (pullCompIso' Λ a2 a1 a ha).hom (lsh j'' Λ) ≫
        (Functor.associator (pull a1 Λ) (pull a2 Λ) (lsh j'' Λ)).hom ≫
        Functor.whiskerLeft (pull a1 Λ) (lshCell Λ j' b2 a2 j'' w2) ≫
        (Functor.associator (pull a1 Λ) (lsh j' Λ) (pull b2 Λ)).inv ≫
        Functor.whiskerRight (lshCell Λ j b1 a1 j' w1) (pull b2 Λ) ≫
        (Functor.associator (lsh j Λ) (pull b1 Λ) (pull b2 Λ)).hom) =
      conjugateEquiv ((lshPullAdj j Λ).comp ((pullAdj b1 Λ).comp (pullAdj b2 Λ)))
        (((lshPullAdj j Λ).comp (pullAdj b1 Λ)).comp (pullAdj b2 Λ))
        (Functor.associator (lsh j Λ) (pull b1 Λ) (pull b2 Λ)).hom ≫
      conjugateEquiv (((lshPullAdj j Λ).comp (pullAdj b1 Λ)).comp (pullAdj b2 Λ))
        (((pullAdj a1 Λ).comp (lshPullAdj j' Λ)).comp (pullAdj b2 Λ))
        (Functor.whiskerRight (lshCell Λ j b1 a1 j' w1) (pull b2 Λ)) ≫
      conjugateEquiv (((pullAdj a1 Λ).comp (lshPullAdj j' Λ)).comp (pullAdj b2 Λ))
        ((pullAdj a1 Λ).comp ((lshPullAdj j' Λ).comp (pullAdj b2 Λ)))
        (Functor.associator (pull a1 Λ) (lsh j' Λ) (pull b2 Λ)).inv ≫
      conjugateEquiv ((pullAdj a1 Λ).comp ((lshPullAdj j' Λ).comp (pullAdj b2 Λ)))
        ((pullAdj a1 Λ).comp ((pullAdj a2 Λ).comp (lshPullAdj j'' Λ)))
        (Functor.whiskerLeft (pull a1 Λ) (lshCell Λ j' b2 a2 j'' w2)) ≫
      conjugateEquiv ((pullAdj a1 Λ).comp ((pullAdj a2 Λ).comp (lshPullAdj j'' Λ)))
        (((pullAdj a1 Λ).comp (pullAdj a2 Λ)).comp (lshPullAdj j'' Λ))
        (Functor.associator (pull a1 Λ) (pull a2 Λ) (lsh j'' Λ)).hom ≫
      conjugateEquiv (((pullAdj a1 Λ).comp (pullAdj a2 Λ)).comp (lshPullAdj j'' Λ))
        ((pullAdj a Λ).comp (lshPullAdj j'' Λ))
        (Functor.whiskerRight (pullCompIso' Λ a2 a1 a ha).hom (lsh j'' Λ)) := by
    simp only [conjugateEquiv_comp, Category.assoc]
  have hR : conjugateEquiv ((lshPullAdj j Λ).comp ((pullAdj b1 Λ).comp (pullAdj b2 Λ)))
      ((pullAdj a Λ).comp (lshPullAdj j'' Λ))
      (lshCell Λ j b a j'' w ≫ Functor.whiskerLeft (lsh j Λ) (pullCompIso' Λ b2 b1 b hb).hom) =
      conjugateEquiv ((lshPullAdj j Λ).comp ((pullAdj b1 Λ).comp (pullAdj b2 Λ)))
        ((lshPullAdj j Λ).comp (pullAdj b Λ))
        (Functor.whiskerLeft (lsh j Λ) (pullCompIso' Λ b2 b1 b hb).hom) ≫
      conjugateEquiv ((lshPullAdj j Λ).comp (pullAdj b Λ)) ((pullAdj a Λ).comp (lshPullAdj j'' Λ))
        (lshCell Λ j b a j'' w) := by
    rw [conjugateEquiv_comp]
  have p3 : conjugateEquiv (((pullAdj a1 Λ).comp (lshPullAdj j' Λ)).comp (pullAdj b2 Λ))
      ((pullAdj a1 Λ).comp ((lshPullAdj j' Λ).comp (pullAdj b2 Λ)))
      (Functor.associator (pull a1 Λ) (lsh j' Λ) (pull b2 Λ)).inv =
      (Functor.associator (push b2 Λ) (pull j' Λ) (push a1 Λ)).inv :=
    conj_inv_of_hom _ _ (Functor.associator (pull a1 Λ) (lsh j' Λ) (pull b2 Λ))
      (Functor.associator (push b2 Λ) (pull j' Λ) (push a1 Λ))
      (conjugateEquiv_associator_hom (pullAdj a1 Λ) (lshPullAdj j' Λ) (pullAdj b2 Λ))
  rw [hL, hR, conjugateEquiv_associator_hom, conjugateEquiv_whiskerRight, conj_lshCell, p3,
    conjugateEquiv_whiskerLeft, conj_lshCell, conjugateEquiv_associator_hom, conjugateEquiv_whiskerRight,
    conj_pullCompIso', conjugateEquiv_whiskerLeft, conj_pullCompIso', conj_lshCell]
  refine NatTrans.ext (funext fun G => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp]
  exact bcCell_pasteH j'' j' j b2 b1 a2 a1 w2 w1 b a hb ha w G

/-- **Vertical pasting of extension-by-zero cells** (at an object). -/
theorem lshPaste (F : EtSh Λ U) :
    (lsh j'' Λ).map ((pullCompIso' Λ a2 a1 a ha).hom.app F) ≫
      (lshCell Λ j' b2 a2 j'' w2).app ((pull a1 Λ).obj F) ≫
      (pull b2 Λ).map ((lshCell Λ j b1 a1 j' w1).app F) =
    (lshCell Λ j b a j'' w).app F ≫ (pullCompIso' Λ b2 b1 b hb).hom.app ((lsh j Λ).obj F) := by
  have e := congrArg (fun t => t.app F) (lshPaste_nt j j' j'' a1 b1 w1 a2 b2 w2 a b ha hb w)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id] at e
  exact e

end LshPaste

section CubeJ

variable {U Z U₁ Z₁ U₂ Z₂ U'' Z'' : Scheme.{u}} (j : U ⟶ Z) (j₁ : U₁ ⟶ Z₁) (j₂ : U₂ ⟶ Z₂) (j'' : U'' ⟶ Z'')
  [Etale j] [Etale j₁] [Etale j₂] [Etale j'']
  (a1 : U₁ ⟶ U) (b1 : Z₁ ⟶ Z) (w1 : a1 ≫ j = j₁ ≫ b1)
  (a2 : U'' ⟶ U₁) (b2 : Z'' ⟶ Z₁) (w2 : a2 ≫ j₁ = j'' ≫ b2)
  (κa1 : U₂ ⟶ U) (κb1 : Z₂ ⟶ Z) (v1 : κa1 ≫ j = j₂ ≫ κb1)
  (κa2 : U'' ⟶ U₂) (κb2 : Z'' ⟶ Z₂) (v2 : κa2 ≫ j₂ = j'' ≫ κb2)
  (ha : κa2 ≫ κa1 = a2 ≫ a1) (hb : κb2 ≫ κb1 = b2 ≫ b1)

/-- **Generic lsh face of the cube**: two vertical pastings of extension-by-zero cells of the same outer
square agree. -/
theorem cubeJ_gen (F : EtSh Λ U) :
    (lsh j'' Λ).map ((pullCompIso' Λ κa2 κa1 (κa2 ≫ κa1) rfl).inv.app F ≫
        (pullCompIso' Λ a2 a1 (κa2 ≫ κa1) ha).hom.app F) ≫
      (lshCell Λ j₁ b2 a2 j'' w2).app ((pull a1 Λ).obj F) ≫
      (pull b2 Λ).map ((lshCell Λ j b1 a1 j₁ w1).app F) ≫
      (pullCompIso' Λ b2 b1 (κb2 ≫ κb1) hb).inv.app ((lsh j Λ).obj F) =
    (lshCell Λ j₂ κb2 κa2 j'' v2).app ((pull κa1 Λ).obj F) ≫
      (pull κb2 Λ).map ((lshCell Λ j κb1 κa1 j₂ v1).app F) ≫
      (pullCompIso' Λ κb2 κb1 (κb2 ≫ κb1) rfl).inv.app ((lsh j Λ).obj F) := by
  have w : (κa2 ≫ κa1) ≫ j = j'' ≫ (κb2 ≫ κb1) := by
    rw [Category.assoc, v1, ← Category.assoc, v2, Category.assoc]
  have e1 := lshPaste j j₁ j'' a1 b1 w1 a2 b2 w2 (κa2 ≫ κa1) (κb2 ≫ κb1) ha hb w F
  have e2 := lshPaste j j₂ j'' κa1 κb1 v1 κa2 κb2 v2 (κa2 ≫ κa1) (κb2 ≫ κb1) rfl rfl w F
  rw [Functor.map_comp, Category.assoc, reassoc_of% e1, Iso.hom_inv_id_app, Category.comp_id,
    ← cancel_epi ((lsh j'' Λ).map ((pullCompIso' Λ κa2 κa1 (κa2 ≫ κa1) rfl).hom.app F)), ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% e2, Iso.hom_inv_id_app,
    Category.comp_id]

end CubeJ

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

/-- **The pull/push chain of `conj (trJ.inv)` is the base change cell** (generic in the isomorphisms). -/
theorem trJK_gen :
    Functor.whiskerRight (pullIsoPushInv Λ fZ).inv (pull j1 Λ) ≫ (pullCompIso Λ j1 fZ.hom).inv ≫
      (pullCongr Λ hj).hom ≫ (pullCompIso Λ fX.hom j2).hom ≫
      Functor.whiskerLeft (pull j2 Λ) (pullIsoPushInv Λ fX).hom = bcCell Λ j2 j1 fZ.inv fX.inv w := by
  refine NatTrans.ext (funext fun G => ?_)
  simp only [NatTrans.comp_app]
  exact trJ_gen_app j1 j2 fX fZ hj w G _ (trJ_hC1 j1 fZ G)
    _ (fun T Z a x => pullCompIso_inv_pbSec j1 fZ.hom a x)
    _ (trJ_hC3 j1 j2 fX fZ hj G)
    _ (fun T Z a x => pullCompIso_hom_pbSec fX.hom j2 a x)
    _ (trJ_hC5 j2 fX G) _ rfl

end Gen

section TrJ

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- **`trJ.inv` is the extension-by-zero base change cell of the square `d.hj`.** -/
theorem trJ_inv_eq : (trJ Λ d).inv = lshCell Λ c₁.j d.eZ.hom d.eX.hom c₂.j d.hj.symm :=
  (conjugateEquiv ((lshPullAdj c₁.j Λ).comp (pullAdj d.eZ.hom Λ))
    ((pullAdj d.eX.hom Λ).comp (lshPullAdj c₂.j Λ))).injective (by
      rw [conj_trJ_inv, conj_lshCell]
      exact trJK_gen c₁.j c₂.j d.eX.symm d.eZ.symm d.hj' d.hj.symm)

end TrJ

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PpSq =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, closed piece): `pullPushSq` is a base change cell

**`closedBC_hom_eq`**: EtPBC `closedBC f g M` is the canonical cell `bcCell (fst, g, f, snd)`.
**`pullPushSq_hom_eq`**: for any pullback square `sq : IsPullback a b f g` (`f` a closed immersion), EtLeray's
`pullPushSq sq M : g^* f_* M ≅ b_* a^* M` is the base change cell `bcCell (a, g, f, b)` (section computation:
`ppsq_sec_gen` with every component abstract, site identity `ppsq_site`).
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

section PpSq

end PpSq

section PpSqGen

end PpSqGen

section PpSq2

variable {Z P P' W : Scheme.{u}} {f : Z ⟶ P} [IsClosedImmersion f] {g : P' ⟶ P} {a : W ⟶ Z} {b : W ⟶ P'}

/-- **`pullPushSq` is the base change cell of its square.** -/
theorem pullPushSq_hom_eq (sq : IsPullback a b f g) (M : EtSh Λ Z) :
    (pullPushSq sq M).hom = (bcCell Λ a g f b sq.w.symm).app M := by
  rw [pullPushSq_eq]
  simp only [Iso.trans_hom]
  rw [Functor.mapIso_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_hom, Iso.trans_hom,
    Iso.app_hom, Iso.app_hom, Iso.symm_hom]
  refine pull_hom_ext g (fun V x => ?_)
  refine Eq.trans ?_ (bcCell_pbSecN a g f b sq.w.symm M _ rfl x).symm
  exact ppsq_sec_gen _ _ _ M sq.isoPullback.hom sq.isoPullback_hom_snd sq.isoPullback_hom_fst sq.w.symm
    (closedBC f g M).hom (fun V x => bcCell_pbSecN _ _ _ _ _ M _ (closedBC_hom_eq M) x)
    ((pushPullIso sq.isoPullback.hom _).inv) (fun _ _ => rfl)
    _ (pushCompIso_hom_sec _ _ _)
    _ (pushCongr_hom_sec _ _)
    _ (fun a' x => pullCompIso_inv_pbSec _ _ a' x)
    _ (fun a' x => pullCongr_pbSec _ a' x) V x

end PpSq2

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PlSq =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, open piece, conjugates): the cell `plsqN`

For a square `w0 : p ≫ f = s ≫ g` (`f`, `s` étale) and `e : W ⟶ Q` étale with `e ≫ p = a`, `e ≫ s = b`,
**`plsqN`** is the composite `b_! a^* ⟶ b_! e^* p^* ⟶ (e ≫ s)_! e^* p^* ⟶ s_! e_! e^* p^* ⟶ s_! p^* ⟶ g^* f_!`
(the last arrow `lshCell (f, g, p, s)`), the shape of EtLeray's `pullLshSq`.
**`conj_plsqN`**: its conjugate is `bcCell (s, f, g, p)` followed by the unit of `e` and the comparison
isomorphisms (`conj_counit_gen` computes the conjugate of the counit piece).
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

section PlSq

variable {U X V W Q : Scheme.{u}} (f : U ⟶ X) [Etale f] (g : V ⟶ X) (p : Q ⟶ U) (s : Q ⟶ V) [Etale s]
  (w0 : p ≫ f = s ≫ g) (e : W ⟶ Q) [Etale e] {a : W ⟶ U} {b : W ⟶ V} [Etale b]
  (hf : e ≫ p = a) (hs : e ≫ s = b)

/-- **The conjugate of `plsqN`.** -/
theorem conj_plsqN :
    conjugateEquiv ((lshPullAdj f Λ).comp (pullAdj g Λ)) ((pullAdj a Λ).comp (lshPullAdj b Λ))
      (plsqN Λ f g p s w0 e hf hs) =
    bcCell Λ s f g p w0 ≫ Functor.whiskerLeft (pull s Λ) (Functor.whiskerRight (pullAdj e Λ).unit (push p Λ)) ≫
      Functor.whiskerRight (pullCompIso Λ e s).inv (push e Λ ⋙ push p Λ) ≫
      Functor.whiskerRight (pullCongr Λ hs).hom (push e Λ ⋙ push p Λ) ≫
      Functor.whiskerLeft (pull b Λ)
        ((pushCompIso Λ e p).hom ≫ (RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) hf).hom) := by
  have hc : conjugateEquiv ((lshPullAdj f Λ).comp (pullAdj g Λ)) ((pullAdj a Λ).comp (lshPullAdj b Λ))
      (plsqN Λ f g p s w0 e hf hs) =
      conjugateEquiv ((lshPullAdj f Λ).comp (pullAdj g Λ)) ((pullAdj p Λ).comp (lshPullAdj s Λ))
        (lshCell Λ f g p s w0) ≫
      conjugateEquiv ((pullAdj p Λ).comp (lshPullAdj s Λ))
        (((pullAdj p Λ).comp (pullAdj e Λ)).comp ((lshPullAdj e Λ).comp (lshPullAdj s Λ)))
        (Functor.whiskerLeft (pull p Λ) (Functor.whiskerRight (lshPullAdj e Λ).counit (lsh s Λ))) ≫
      conjugateEquiv (((pullAdj p Λ).comp (pullAdj e Λ)).comp ((lshPullAdj e Λ).comp (lshPullAdj s Λ)))
        (((pullAdj p Λ).comp (pullAdj e Λ)).comp (lshPullAdj (e ≫ s) Λ))
        (Functor.whiskerLeft (pull p Λ ⋙ pull e Λ) (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) e s).hom) ≫
      conjugateEquiv (((pullAdj p Λ).comp (pullAdj e Λ)).comp (lshPullAdj (e ≫ s) Λ))
        (((pullAdj p Λ).comp (pullAdj e Λ)).comp (lshPullAdj b Λ))
        (Functor.whiskerLeft (pull p Λ ⋙ pull e Λ) (RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) hs).inv) ≫
      conjugateEquiv (((pullAdj p Λ).comp (pullAdj e Λ)).comp (lshPullAdj b Λ))
        ((pullAdj a Λ).comp (lshPullAdj b Λ))
        (Functor.whiskerRight ((pullCongr Λ hf).inv ≫ (pullCompIso Λ e p).hom) (lsh b Λ)) := by
    simp only [conjugateEquiv_comp, plsqN, Category.assoc]
  have c4 := conj_counit_gen (pullAdj p Λ) (pullAdj e Λ) (lshPullAdj e Λ) (lshPullAdj s Λ)
  have c3 := (conjugateEquiv_whiskerLeft ((lshPullAdj e Λ).comp (lshPullAdj s Λ)) (lshPullAdj (e ≫ s) Λ)
    ((pullAdj p Λ).comp (pullAdj e Λ)) (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) e s).hom).trans
    (congrArg (fun t => Functor.whiskerRight t (push e Λ ⋙ push p Λ)) (conj_lshCompIso e s))
  have c2 := (conjugateEquiv_whiskerLeft (lshPullAdj (e ≫ s) Λ) (lshPullAdj b Λ)
    ((pullAdj p Λ).comp (pullAdj e Λ)) (RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) hs).inv).trans
    (congrArg (fun t => Functor.whiskerRight t (push e Λ ⋙ push p Λ)) (conj_lshCongr_inv hs))
  have c1x : conjugateEquiv ((pullAdj p Λ).comp (pullAdj e Λ)) (pullAdj a Λ)
      ((pullCongr Λ hf).inv ≫ (pullCompIso Λ e p).hom) =
      (pushCompIso Λ e p).hom ≫ (RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) hf).hom := by
    rw [← conjugateEquiv_comp _ (pullAdj (e ≫ p) Λ), conj_pullCompIso, conj_pullCongr_inv]
  have c1 := (conjugateEquiv_whiskerRight ((pullAdj p Λ).comp (pullAdj e Λ)) (pullAdj a Λ) (lshPullAdj b Λ)
    ((pullCongr Λ hf).inv ≫ (pullCompIso Λ e p).hom)).trans
    (congrArg (fun t => Functor.whiskerLeft (pull b Λ) t) c1x)
  rw [hc, conj_lshCell, c4, c3, c2, c1]

/-- The base change side of `conj_plsqN` is `bcCell (b, f, g, a)` (sections, `ppsq_sec_gen`). -/
theorem plsq_bc (w : a ≫ f = b ≫ g) :
    bcCell Λ s f g p w0 ≫ Functor.whiskerLeft (pull s Λ) (Functor.whiskerRight (pullAdj e Λ).unit (push p Λ)) ≫
      Functor.whiskerRight (pullCompIso Λ e s).inv (push e Λ ⋙ push p Λ) ≫
      Functor.whiskerRight (pullCongr Λ hs).hom (push e Λ ⋙ push p Λ) ≫
      Functor.whiskerLeft (pull b Λ)
        ((pushCompIso Λ e p).hom ≫ (RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) hf).hom) =
    bcCell Λ b f g a w := by
  obtain ⟨Bc, hBc⟩ : ∃ T, T = bcCell Λ s f g p w0 := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ T, T = pullCongr Λ hs := ⟨_, rfl⟩
  obtain ⟨Qc, hQc⟩ : ∃ T, T = RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) hf := ⟨_, rfl⟩
  rw [← hBc, ← hPc, ← hQc]
  refine NatTrans.ext (funext fun N => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map]
  have e1 := (pushCompIso Λ e p).hom.naturality ((pullCompIso Λ e s).inv.app N ≫ Pc.hom.app N)
  have e2 := Qc.hom.naturality ((pullCompIso Λ e s).inv.app N ≫ Pc.hom.app N)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at e1 e2
  rw [reassoc_of% e1, e2, ← Functor.map_comp]
  refine pull_hom_ext f (fun V x => ?_)
  refine Eq.trans ?_ (bcCell_pbSecN b f g a w N _ rfl x).symm
  exact ppsq_sec_gen s p w0 N e hf hs w _
    (fun V x => bcCell_pbSecN _ _ _ _ _ N _ (congrArg (fun t => NatTrans.app t N) hBc) x)
    _ (fun T t => unit_pbSec e _ T t)
    _ (pushCompIso_hom_sec _ _ _)
    _ (fun U t => by rw [hQc]; exact pushCongr_hom_sec _ _ U t)
    _ (fun a' x => pullCompIso_inv_pbSec _ _ a' x)
    _ (fun a' x => by rw [hPc]; exact pullCongr_pbSec _ a' x) V x

/-- **`plsqN` is the extension-by-zero base change cell of the square `a ≫ f = b ≫ g`.** -/
theorem plsqN_eq (w : a ≫ f = b ≫ g) : plsqN Λ f g p s w0 e hf hs = lshCell Λ f g a b w :=
  (conjugateEquiv ((lshPullAdj f Λ).comp (pullAdj g Λ)) ((pullAdj a Λ).comp (lshPullAdj b Λ))).injective
    (by rw [conj_plsqN, plsq_bc, conj_lshCell])

end PlSq

section PlSq2

variable {U X V W : Scheme.{u}} {f : U ⟶ X} [Etale f] {g : V ⟶ X} {a : W ⟶ U} {b : W ⟶ V} [Etale b]

/-- **`pullLshSq` is the extension-by-zero base change cell of its square.** -/
theorem pullLshSq_inv_eq (sq : IsPullback a b f g) (F : EtSh Λ U) :
    (pullLshSq sq F).inv = (lshCell Λ f g a b sq.w).app F := by
  rw [← plsqN_eq f g (pullback.fst f g) (pullback.snd f g) pullback.condition sq.isoPullback.hom
    sq.isoPullback_hom_fst sq.isoPullback_hom_snd sq.w, plsqN_app, pullLshSq_eq]
  simp only [Iso.trans_inv]
  repeat rw [Functor.mapIso_inv]
  rw [Iso.trans_inv]
  repeat rw [Iso.app_inv]
  repeat rw [Iso.symm_inv]
  rw [lshPullIso_hom, lshPullBC_inv_eq]
  simp only [Category.assoc]

end PlSq2

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkO =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step 3): the outer face of `openKeyIso`

Generic: schemes `Y` (σ `sY`), `Zd` (`sZ`), `A` (`sA`), `Pb` (`sPb`), the square `wβ0 : prY ≫ jd = jA ≫ prZ`.
**`okOuter`**: given the inner face `hin` (on `Pb`), the derived pieces commute: from `bcMorSq_natural` (twice)
and the cube `okCube`. The `prY'`/`sY'` copies (equal by `rfl` at the instance) keep the instance syntactic.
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

section Outer

variable {Y Zd A Pb : Scheme.{u}} {jd : Y ⟶ Zd} {prZ : A ⟶ Zd} {prY : Pb ⟶ Y} {jA : Pb ⟶ A}
  {sY : Y ⟶ Y} {sZ : Zd ⟶ Zd} {sA : A ⟶ A} {sPb : Pb ⟶ Pb}
  (wβ0 : prY ≫ jd = jA ≫ prZ) (wg : prZ ≫ sZ = sA ≫ prZ) (whf : prY ≫ sY = sPb ≫ prY)
  (wdj : sY ≫ jd = jd ≫ sZ) (wd : sPb ≫ jA = jA ≫ sA) (q : ℕ) {M M' : EtSh Λ A} {E E' : EtSh Λ Pb}
  (X1 : (pull jA Λ).obj M ⟶ E) (X1' : (pull jA Λ).obj M' ⟶ E') (Nc : (pull sA Λ).obj M ⟶ M')
  (ET : (pull sPb Λ).obj E ⟶ E')
  (hin : (pull sPb Λ).map X1 ≫ ET = (sqQ jA jA sA sPb wd).hom.app M ≫ (pull jA Λ).map Nc ≫ X1')

include hin in
/-- **The outer face of `openKeyIso`** (generic). -/
theorem okOuter :
    (pull sY Λ).map (bcMorSq Λ jA jd prZ prY wβ0 q M ≫ ((push prY Λ).rightDerived q).map X1) ≫
        bcMorSq Λ sPb sY prY prY whf q E ≫ ((push prY Λ).rightDerived q).map ET =
      (sqQ jd jd sZ sY wdj).hom.app (((push prZ Λ).rightDerived q).obj M) ≫
        (pull jd Λ).map (bcMorSq Λ sA sZ prZ prZ wg q M ≫ ((push prZ Λ).rightDerived q).map Nc) ≫
        bcMorSq Λ jA jd prZ prY wβ0 q M' ≫ ((push prY Λ).rightDerived q).map X1' := by
  rw [CategoryTheory.Functor.map_comp, Category.assoc, bcMorSq_natural_assoc,
    CategoryTheory.Functor.map_comp (pull jd Λ), Category.assoc, bcMorSq_natural_assoc,
    reassoc_of% (okCube wβ0 wβ0 wg whf wdj wd q M), ← CategoryTheory.Functor.map_comp, hin,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]

end Outer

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

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (d : CptIso c c)

/-- **`cptTr` component, generic HEq form**: `(cptTr d).hom.app F` is `bcMorSq ≫ R^q.map (bcCell ≫ i_*(T F))`
written with arbitrary (HEq-equal) names for the fields of `c` and `d`; `R^q.map` carries explicit objects. -/
theorem cptTr_heq_gen (q : ℕ) (F : EtSh Λ X) {Za Pa : Scheme.{u}} (hZ : c.Z = Za) (hP : c.P = Pa)
    (ia : Za ⟶ Pa) (hi : HEq c.i ia) (ja : X ⟶ Za) [Etale ja] (hj : HEq c.j ja) (fa : Pa ⟶ B)
    (hfa : HEq c.fbar fa) (sZ : Za ⟶ Za) (hsZ : HEq d.eZ.hom sZ) (sP : Pa ⟶ Pa) (hsP : HEq d.eP.hom sP)
    (sB : B ⟶ B) (hsB : d.eB.hom = sB) (wi : ia ≫ sP = sZ ≫ ia) (wf : fa ≫ sB = sP ≫ fa)
    (T : lsh ja Λ ⋙ pull sZ Λ ≅ pull d.eX.hom Λ ⋙ lsh ja Λ) (hT : HEq T (trJ Λ d)) :
    HEq ((cptTr d Λ q).hom.app F)
      (bcMorSq Λ sP sB fa fa wf q ((push ia Λ).obj ((lsh ja Λ).obj F)) ≫
        ((push fa Λ).rightDerived q).map (X := (pull sP Λ).obj ((push ia Λ).obj ((lsh ja Λ).obj F)))
          (Y := (push ia Λ).obj ((lsh ja Λ).obj ((pull d.eX.hom Λ).obj F)))
          ((bcCell Λ sZ sP ia ia wi).app ((lsh ja Λ).obj F) ≫ (push ia Λ).map (T.hom.app F) :)) := by
  subst hZ hP hsB
  cases hi; cases hj; cases hfa; cases hsZ; cases hsP; cases hT
  rw [cptTr, asIso_hom, cptNatTr_app, extTr_hom_app, trI_hom_app]
  exact comp_heq_gen _ _ _ _ (by exact rfl) (by exact rfl) (by exact rfl) (by exact HEq.rfl) (map_heq_gen2 _ _ (by exact rfl) _ _ (by exact rfl) (by exact rfl)
    (comp_heq_gen _ _ _ _ (by exact rfl) (by exact rfl) (by exact rfl) (app_heq_gen _ _ (by exact rfl) (by exact rfl) (by exact HEq.rfl) (by exact rfl)) (by exact HEq.rfl)))

end GenB2

section BC

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d0 : CptIso c0 c0) (eY : Y ≅ Y)
  (hg : g ≫ d0.eB.hom = eY.hom ≫ g)

theorem cptTr_bc_heq (q : ℕ) (F : EtSh Λ (pullback f0 g))
    (T : lsh (bcJ c0 (g := g)) Λ ⋙ pull (bcSZ c0 d0 eY hg) Λ ≅
      pull (cptIsoBC d0 eY hg).eX.hom Λ ⋙ lsh (bcJ c0 (g := g)) Λ)
    (hT : T = trJ Λ (cptIsoBC d0 eY hg)) :
    HEq ((cptTr (cptIsoBC d0 eY hg) Λ q).hom.app F)
      (bcMorSq Λ (bcSP c0 d0 eY hg) eY.hom (pullback.snd c0.fbar g) (pullback.snd c0.fbar g)
          (bcSP_hf c0 d0 eY hg) q ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj F)) ≫
        ((push (pullback.snd c0.fbar g) Λ).rightDerived q).map (X := (pull (bcSP c0 d0 eY hg) Λ).obj ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj F))) (Y := ((push (bcI c0 (g := g)) Λ).obj ((lsh (bcJ c0 (g := g)) Λ).obj ((pull (cptIsoBC d0 eY hg).eX.hom Λ).obj F))))
          ((bcCell Λ (bcSZ c0 d0 eY hg) (bcSP c0 d0 eY hg) (bcI c0 (g := g)) (bcI c0 (g := g))
              (bcSP_hi c0 d0 eY hg)).app ((lsh (bcJ c0 (g := g)) Λ).obj F) ≫
            (push (bcI c0 (g := g)) Λ).map (T.hom.app F) :)) :=
  cptTr_heq_gen (c0.baseChange g) (cptIsoBC d0 eY hg) q F (Za := pullback (c0.i ≫ c0.fbar) g)
    (Pa := pullback c0.fbar g) rfl rfl (bcI c0 (g := g)) HEq.rfl
    (bcJ c0 (g := g)) HEq.rfl (pullback.snd c0.fbar g) HEq.rfl (bcSZ c0 d0 eY hg) HEq.rfl
    (bcSP c0 d0 eY hg) HEq.rfl eY.hom rfl (bcSP_hi c0 d0 eY hg) (bcSP_hf c0 d0 eY hg) T (heq_of_eq hT)

end BC

section OpenKey

end OpenKey

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsSigA =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: helpers for the σ-square of `keyIso`

* `keyAsm_gen2`: `keyAsm_gen` with `v = v1 ≫ v2` (right-associated);
* `tM_eq`: the two spellings of `T_M` agree (congruence, cheap kernel);
* `keyIso_eq'`: `keyIso` as `closedKeyIso ≪≫ i_*(ε⁻¹ ≪≫ j_!(pullIsoRes⁻¹ ≪≫ openKeyIso))` (`rfl`, any instance);
* (`keySigma` itself is in `KsSig`): `eP^*(keyIso F) ≫ bcCell.app (j_! RSh F) ≫ i_*(trJ.app ≫ j_!(cptTr.app F)) =
  bcMorSq' ≫ R'.map (bcCell'.app N0 ≫ prodI_*(TP.hom.app F)) ≫ keyIso (σX^*F)` (σ-data as hypotheses).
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

section AsmGen2

end AsmGen2

section KeyEq

end KeyEq

section TMeq

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)
  {sA : pullback c0.fbar (d.i ≫ d.fbar) ⟶ pullback c0.fbar (d.i ≫ d.fbar)}
  (wg : pullback.snd c0.fbar (d.i ≫ d.fbar) ≫ dd.eZ.hom = sA ≫ pullback.snd c0.fbar (d.i ≫ d.fbar))
  (wP : iP c0 d ≫ sA = prSZ c0 d d0 dd hB ≫ iP c0 d)

/-- `T_M` (`midSh` form, `okFaceC` / `keyInner`) = `T_M` (unfolded form, `keyClosed`); congruence proof
(`bcMorSq` is a regular head, so its `midSh` argument is compared args-first). -/
theorem tM_eq (q : ℕ) (F : EtSh Λ (pullback f0 g))
    (TP : lsh (prodJ c0 d) Λ ⋙ pull (prSZ c0 d d0 dd hB) Λ ≅
      pull (cptIsoBC d0 dd.eX hg).eX.hom Λ ⋙ lsh (prodJ c0 d) Λ) :
    (bcMorSq Λ sA dd.eZ.hom (prZ c0 d) (prZ c0 d) wg q (midSh c0 d F) ≫
          ((push (prZ c0 d) Λ).rightDerived q).map (X := (pull sA Λ).obj (midSh c0 d F))
            (Y := midSh c0 d ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
            ((bcCell Λ (prSZ c0 d d0 dd hB) sA (iP c0 d) (iP c0 d) wP).app ((lsh (prodJ c0 d) Λ).obj F) ≫
              (push (iP c0 d) Λ).map (TP.hom.app F) :)) =
      (bcMorSq Λ sA dd.eZ.hom (prZ c0 d) (prZ c0 d) wg q ((push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)) ≫
          ((push (prZ c0 d) Λ).rightDerived q).map (X := (pull sA Λ).obj ((push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)))
            (Y := (push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))
            ((bcCell Λ (prSZ c0 d d0 dd hB) sA (iP c0 d) (iP c0 d) wP).app ((lsh (prodJ c0 d) Λ).obj F) ≫
              (push (iP c0 d) Λ).map (TP.hom.app F) :)) :=
  eq_of_heq (comp_heq_gen _ _ _ _ (by exact rfl) (by exact rfl) (by exact rfl) (by exact HEq.rfl)
    (map_heq_gen2 _ _ (by exact rfl) _ _ (by exact rfl) (by exact rfl) (by exact HEq.rfl)))

end TMeq

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_LshCo =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face B): the counit of `j_! ⊣ j^*` under an isomorphism square

**`lshPullAdj_counit_app`**: the counit of `lshPullAdj` is `j_!(pullIsoRes) ≫` the counit of `lshAdj`.
**`mate_lshCell`**: the mate of KsGen `lshCell` (along `j_! ⊣ j^*`, `j'_! ⊣ j'^*`) is `Mate.sqQ`, the pull-pull
square (Mathlib `iterated_mateEquiv_conjugateEquiv` + `conj_lshCell`). **`lshCell_counit`** and the
`CptIso` form **`trJ_counit`**: `eZ^*(ε_M) = trJ.hom ≫ j₂_!(sqQ) ≫ ε_{eZ^* M}`.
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

section Counit

end Counit

section Mate

end Mate

section TrJ

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- **Face B**: `eZ^*(ε_M) = trJ.hom ≫ j₂_!(sqQ) ≫ ε_{eZ^* M}` for `j_! ⊣ j^*`. -/
theorem trJ_counit (M : EtSh Λ c₁.Z) :
    (pull d.eZ.hom Λ).map ((lshPullAdj c₁.j Λ).counit.app M) =
      (trJ Λ d).hom.app ((pull c₁.j Λ).obj M) ≫
        (lsh c₂.j Λ).map ((Mate.sqQ c₂.j c₁.j d.eZ.hom d.eX.hom d.hj.symm).hom.app M) ≫
          (lshPullAdj c₂.j Λ).counit.app ((pull d.eZ.hom Λ).obj M) := by
  rw [← lshCell_counit c₁.j d.eZ.hom d.eX.hom c₂.j d.hj.symm M, ← trJ_inv_eq, Iso.hom_inv_id_app_assoc]

end TrJ

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsCon =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: the concrete σ-square of `keyIso` in `extTr` form

* `lhsC_gen`, `rhsC_gen`: two category-level reassociation / congruence helpers;
* `extTrP_eq`: `(extTr dP).hom.app F` = `bcCell(prSZ, sigP, prodI, prodI).app (prodJ_! F) ≫ prodI_*(trJ dP .app F)`
  at the `keySigma` object spellings (HEq congruence, cheap kernel);
* **`keySigmaC`**: for σ-data `d0 : CptIso c0 c0`, `dd : CptIso d d` over a common `σ_S` and
  `dbc = cptIsoBC d0 dd.eX hg`, `dP = cptIsoProd d0 dd hB`:
  `σ_Pd^*(keyIso F) ≫ extTr dd .app (R^q F) ≫ d.ext(cptTr dbc .app F) =
   bcMorSq(sigP, σ_Pd) ≫ R^q snd_*(extTr dP .app F) ≫ keyIso (σ_X^* F)`.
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

section CGen

end CGen

variable {Λ : Type u} [CommRing Λ]

section KsCon

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)

/-- `extTr dP` at `F`, in the `keySigma` spelling (`prodI`, `prodJ`, `prSZ`, `sigP`, `σ_X = dbc.eX`). -/
theorem extTrP_eq (F : EtSh Λ (pullback f0 g)) :
    @Eq ((pull (sigP c0 d d0 dd hB) Λ).obj ((push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)) ⟶
        (push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))
      ((extTr (cptIsoProd d0 dd hB) Λ).hom.app F)
      ((bcCell Λ (prSZ c0 d d0 dd hB) (sigP c0 d d0 dd hB) (prodI c0 d) (prodI c0 d)
          (sig_wpi c0 d d0 dd hB)).app ((lsh (prodJ c0 d) Λ).obj F) ≫
        (push (prodI c0 d) Λ).map ((trJ Λ (cptIsoProd d0 dd hB)).hom.app F)) := by
  refine eq_of_heq ((heq_of_eq (extTr_hom_app (cptIsoProd d0 dd hB) F)).trans ?_)
  rw [trI_hom_app]
  exact comp_heq_gen _ _ _ _ (by exact rfl) (by exact rfl) (by exact rfl)
    (app_heq_gen _ _ (by exact rfl) (by exact rfl) (by exact HEq.rfl) (by exact rfl))
    (map_heq_gen2 _ _ (by exact rfl) _ _ (by exact rfl) (by exact rfl) (by exact HEq.rfl))

end KsCon

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KnOpA =====
section

/-!
# S4-EtArith-A, part P5d (2a/3): the data `knOpTh`, `knOpO` of `openNat_gen'` for `openKeyIso`

`knOpTh` (the `bcMorSq` family, with its naturality `knOpTh_nat`) and `knOpO` (`openKeyIso.hom`) are named defs
whose types are spelled exactly as the instantiated binders of `openNat_gen'`, so the (costly) kernel comparisons
with the original spellings happen here; `knOpNat` (file `KnOpB`) is then an aligned application, and
`openKeyIso_natural` (file `KnOp`) restates it in the original spelling.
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

section KnOpA

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

theorem knOpTh_nat (q : ℕ) {G G' : EtSh Λ (pullback c0.fbar (d.i ≫ d.fbar))} (φ : G ⟶ G') :
    (pull d.j Λ).map (((push (prZ c0 d) Λ).rightDerived q).map φ) ≫ knOpTh c0 d q G' = knOpTh c0 d q G ≫ ((push (pullback.snd c0.fbar g) Λ).rightDerived q).map ((pull (mapJ d c0.fbar) Λ).map φ) :=
  bcMorSq_natural Λ _ _ _ _ _ q φ

end KnOpA

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtLeray_TrD =====
section

/-!
# S4-EtLeray, part 26: `rowEquiv` and `lerayRowEquiv` under transport

With the transport data of `NatM` (`eC`, `eD` exact and preserving injectives, `αL`, `αR`, counits
compatible `hε`) and the transport isomorphisms `trIso i N : eD (R^i N) ≅ R'^i (eC N)`:
* **`rowEquiv_transport`**;
* **`lerayRowEquiv_transport`**: `lerayRowEquiv' (eD x ∘ trIso) = tC (lerayRowEquiv x)`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v u v' u' v'' u''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D] [EnoughInjectives D]
variable {C' : Type u''} [Category.{v''} C'] [Abelian C'] [HasExt.{w} C'] [EnoughInjectives C']
variable {D' : Type*} [Category D'] [Abelian D'] [HasExt.{w} D']
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) {L' : D' ⥤ C'} {R' : C' ⥤ D'} (adj' : L' ⊣ R')
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
  [PreservesFiniteLimits R]
variable [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L'] [R'.Additive]
  [PreservesFiniteLimits R']
variable (eC : C ⥤ C') [eC.Additive] [PreservesFiniteLimits eC] [PreservesFiniteColimits eC]
  [eC.PreservesInjectiveObjects]
variable (eD : D ⥤ D') [eD.Additive] [PreservesFiniteLimits eD] [PreservesFiniteColimits eD]
  [eD.PreservesInjectiveObjects]
variable (αL : L ⋙ eC ≅ eD ⋙ L') (αR : R ⋙ eD ≅ eC ⋙ R')
variable (hε : ∀ N : C, L'.map (αR.hom.app N) ≫ adj'.counit.app (eC.obj N) =
  αL.inv.app (R.obj N) ≫ eC.map (adj.counit.app N))
variable (A : D)

include hε in
/-- **`rowEquiv` under transport.** -/
theorem rowEquiv_transport : ∀ (j : ℕ) (N : C) (hI : Injective (R.obj N))
    (hN : ∀ q : ℕ, q ≠ j → IsZero ((R.rightDerived (q + 1)).obj N)) (hI' : Injective (R'.obj (eC.obj N)))
    (hN' : ∀ q : ℕ, q ≠ j → IsZero ((R'.rightDerived (q + 1)).obj (eC.obj N))) (m : ℕ)
    (x : Ext A ((R.rightDerived (j + 1)).obj N) m),
    rowEquiv adj' (eD.obj A) j (eC.obj N) hI' hN' m
        ((x.mapExactFunctor eD).comp (Ext.mk₀ (trIso eC eD αR (j + 1) N).hom) (add_zero m)) =
      tC eC eD αL A N (m + (j + 1)) (rowEquiv adj A j N hI hN m x)
  | 0, N, hI, hN, hI', hN', m, x => by
    have := hI
    have := hI'
    show row1Coker adj' (eD.obj A) (injectiveResolution (eC.obj N)) (fun q => hN' (q + 1) (by omega)) m
        (((x.mapExactFunctor eD).comp (Ext.mk₀ (trIso eC eD αR 1 N).hom) (add_zero m)).comp
          (Ext.mk₀ (r1Iso (injectiveResolution (eC.obj N)) R').hom) (add_zero m)) =
      tC eC eD αL A N (m + 1) (row1Coker adj A (injectiveResolution N) (fun q => hN (q + 1) (by omega)) m
        (x.comp (Ext.mk₀ (r1Iso (injectiveResolution N) R).hom) (add_zero m)))
    rw [transport_row0_key, row1Coker_nat (ePres eC (injectiveResolution N)) (injectiveResolution (eC.obj N))
      (𝟙 _) (eDesc eC (injectiveResolution N)) (InjectiveResolution.desc_commutes_zero _ _ _) adj'
      (eD.obj A) (fun q => hN' (q + 1) (by omega)) (fun q => hN' (q + 1) (by omega)) m, Ext.comp_mk₀_id]
    exact row1Coker_transport adj adj' eC eD αL αR hε A (injectiveResolution N)
      (fun q => hN (q + 1) (by omega)) (fun q => hN' (q + 1) (by omega)) m _
  | j + 1, N, hI, hN, hI', hN', m, x => by
    have := hI
    have := hI'
    have : R.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
    have : R'.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj'
    have hIQ := injective_RQc (injectiveResolution N) R (hN 0 (by omega))
    have hNQ : ∀ q : ℕ, q ≠ j → IsZero ((R.rightDerived (q + 1)).obj (Qc (injectiveResolution N))) :=
      fun q hq => (hN (q + 1) (by omega)).of_iso (dsIso (injectiveResolution N) R q)
    have hIQ' : Injective (R'.obj (eC.obj (Qc (injectiveResolution N)))) :=
      Injective.of_iso (αR.app (Qc (injectiveResolution N))) (eD.injective_obj_of_injective hIQ)
    have hNQ' : ∀ q : ℕ, q ≠ j →
        IsZero ((R'.rightDerived (q + 1)).obj (eC.obj (Qc (injectiveResolution N)))) :=
      fun q hq => (eD.map_isZero (hNQ q hq)).of_iso (trIso eC eD αR (q + 1) (Qc (injectiveResolution N))).symm
    show deltaEquiv (L'.obj (eD.obj A)) (injectiveResolution (eC.obj N)) (m + j) (m + (j + 1 + 1)) (by omega)
        (rowEquiv adj' (eD.obj A) j (Qc (injectiveResolution (eC.obj N)))
          (injective_RQc (injectiveResolution (eC.obj N)) R' (hN' 0 (by omega)))
          (fun q hq => (hN' (q + 1) (by omega)).of_iso (dsIso (injectiveResolution (eC.obj N)) R' q)) m
          (((x.mapExactFunctor eD).comp (Ext.mk₀ (trIso eC eD αR (j + 1 + 1) N).hom) (add_zero m)).comp
            (Ext.mk₀ (dsIso (injectiveResolution (eC.obj N)) R' j).inv) (add_zero m))) =
      tC eC eD αL A N (m + (j + 1 + 1)) (deltaEquiv (L.obj A) (injectiveResolution N) (m + j)
        (m + (j + 1 + 1)) (by omega) (rowEquiv adj A j (Qc (injectiveResolution N)) hIQ hNQ m
          (x.comp (Ext.mk₀ (dsIso (injectiveResolution N) R j).inv) (add_zero m))))
    rw [transport_succ_key, rowEquiv_nat adj' (eD.obj A) j (eQcMap eC (injectiveResolution N)) hIQ' _ hNQ' _ m,
      rowEquiv_transport j (Qc (injectiveResolution N)) hIQ hNQ hIQ' hNQ' m]
    exact transport_delta eC eD αL A N (m + j) _

include hε in
/-- **`lerayRowEquiv` under transport**: `lerayRowEquiv' ((x.mapExactFunctor eD) ∘ trIso i N) =
tC (lerayRowEquiv x)`. -/
theorem lerayRowEquiv_transport : ∀ (i : ℕ) (N : C)
    (hN : ∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero ((R'.rightDerived q).obj (eC.obj N))) (m : ℕ)
    (x : Ext A ((R.rightDerived i).obj N) m),
    lerayRowEquiv adj' (eD.obj A) i (eC.obj N) hN' m
        ((x.mapExactFunctor eD).comp (Ext.mk₀ (trIso eC eD αR i N).hom) (add_zero m)) =
      tC eC eD αL A N (m + i) (lerayRowEquiv adj A i N hN m x)
  | 0, N, hN, hN', m, x => by
    have key : ((x.mapExactFunctor eD).comp (Ext.mk₀ (trIso eC eD αR 0 N).hom) (add_zero m)).comp
        (Ext.mk₀ (R'.rightDerivedZeroIsoSelf.app (eC.obj N)).hom) (add_zero m) =
        tD eC eD αR A N m (x.comp (Ext.mk₀ (R.rightDerivedZeroIsoSelf.app N).hom) (add_zero m)) := by
      simp only [tD, trIso_zero_hom, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
        Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.app_hom, Category.assoc,
        Iso.inv_hom_id_app]
      erw [Category.comp_id]
    show edge adj' (eD.obj A) (eC.obj N) m
        (((x.mapExactFunctor eD).comp (Ext.mk₀ (trIso eC eD αR 0 N).hom) (add_zero m)).comp
          (Ext.mk₀ (R'.rightDerivedZeroIsoSelf.app (eC.obj N)).hom) (add_zero m)) =
      tC eC eD αL A N (m + 0) (edge adj A N m
        (x.comp (Ext.mk₀ (R.rightDerivedZeroIsoSelf.app N).hom) (add_zero m)))
    rw [key]
    exact edge_transport adj adj' eC eD αL αR hε A N m _
  | j + 1, N, hN, hN', m, x => rowEquiv_transport adj adj' eC eD αL αR hε A j N _ _ _ _ m x

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtArith_A_LerB =====
section

/-!
# S4-EtArith-A, part P5b(ii): the Leray transport in the `bcMorGen` calculus

**`lerayRowEquiv_transport_bc`**: for `u : A' ⟶ eD A`,
`lerayRowEquiv_{A'} (u ∘ eD x ∘ bcMorGen) = (L' u ≫ αL⁻¹) ∘ eC (lerayRowEquiv_A x)`
(`lerayRowEquiv_transport` with `trIso = bcMorGen` and `lerayRowEquiv_natA`).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1

universe w v u v' u' v'' u''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D] [EnoughInjectives D]
variable {C' : Type u''} [Category.{v''} C'] [Abelian C'] [HasExt.{w} C'] [EnoughInjectives C']
variable {D' : Type*} [Category D'] [Abelian D'] [HasExt.{w} D']
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) {L' : D' ⥤ C'} {R' : C' ⥤ D'} (adj' : L' ⊣ R')
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
  [PreservesFiniteLimits R]
variable [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L'] [R'.Additive]
  [PreservesFiniteLimits R']
variable (eC : C ⥤ C') [eC.Additive] [PreservesFiniteLimits eC] [PreservesFiniteColimits eC]
  [eC.PreservesInjectiveObjects]
variable (eD : D ⥤ D') [eD.Additive] [PreservesFiniteLimits eD] [PreservesFiniteColimits eD]
  [eD.PreservesInjectiveObjects]
variable (αL : L ⋙ eC ≅ eD ⋙ L') (αR : R ⋙ eD ≅ eC ⋙ R')
variable (hε : ∀ N : C, L'.map (αR.hom.app N) ≫ adj'.counit.app (eC.obj N) =
  αL.inv.app (R.obj N) ≫ eC.map (adj.counit.app N))

include hε in
/-- **The Leray transport, `bcMorGen` form, with a change of source `u : A' ⟶ eD A`.** -/
theorem lerayRowEquiv_transport_bc {A : D} {A' : D'} (u : A' ⟶ eD.obj A) (i : ℕ) (N : C)
    (hN : ∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero ((R'.rightDerived q).obj (eC.obj N))) (m : ℕ)
    (x : Ext A ((R.rightDerived i).obj N) m) :
    lerayRowEquiv adj' A' i (eC.obj N) hN' m ((Ext.mk₀ u).comp ((x.mapExactFunctor eD).comp
        (Ext.mk₀ (bcMorGen R R' eC eD αR.hom i N)) (add_zero m)) (zero_add m)) =
      (Ext.mk₀ (L'.map u ≫ αL.inv.app A)).comp ((lerayRowEquiv adj A i N hN m x).mapExactFunctor eC)
        (zero_add _) := by
  rw [← trIso_eq_bcMorGen eC eD αR i N, lerayRowEquiv_natA adj' u,
    lerayRowEquiv_transport adj adj' eC eD αL αR hε A i N hN hN' m x, tC, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero]

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_LerC =====
section

/-!
# S4-EtArith-A, part P5b(iii): the Leray transport with unit maps (generic)

**`lerayRowEquiv_transport_unit`**: with unit maps `pU : U ⟶ L A`, `pU' : U' ⟶ L' A'`, `uX : U' ⟶ eC U`
compatible with `u : A' ⟶ eD A` (`hu`), the composites `mk₀ pU ∘ lerayRowEquiv` are transported:
`mk₀ pU' ∘ lerayRowEquiv_{A'} (u ∘ eD x ∘ bcMorGen) = uX ∘ eC (mk₀ pU ∘ lerayRowEquiv_A x)`.
**`lerayRowEquiv_transport_iso`**: the same for unit isomorphisms, in the `lerayPushEquiv` shape
`(lerayRowEquiv ..).trans (extIsoLeft pU ..)`; this is the abstract form of `lerayPushEquiv` along an
isomorphism square (`Def_RP_EtArith_A_LerD`).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact

universe w v u v' u' v'' u''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D] [EnoughInjectives D]
variable {C' : Type u''} [Category.{v''} C'] [Abelian C'] [HasExt.{w} C'] [EnoughInjectives C']
variable {D' : Type*} [Category D'] [Abelian D'] [HasExt.{w} D']
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) {L' : D' ⥤ C'} {R' : C' ⥤ D'} (adj' : L' ⊣ R')
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
  [PreservesFiniteLimits R]
variable [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L'] [R'.Additive]
  [PreservesFiniteLimits R']
variable (eC : C ⥤ C') [eC.Additive] [PreservesFiniteLimits eC] [PreservesFiniteColimits eC]
  [eC.PreservesInjectiveObjects]
variable (eD : D ⥤ D') [eD.Additive] [PreservesFiniteLimits eD] [PreservesFiniteColimits eD]
  [eD.PreservesInjectiveObjects]
variable (αL : L ⋙ eC ≅ eD ⋙ L') (αR : R ⋙ eD ≅ eC ⋙ R')
variable (hε : ∀ N : C, L'.map (αR.hom.app N) ≫ adj'.counit.app (eC.obj N) =
  αL.inv.app (R.obj N) ≫ eC.map (adj.counit.app N))

include hε in
/-- **The Leray transport with unit maps** (`lerayRowEquiv_transport_bc` composed with the units). -/
theorem lerayRowEquiv_transport_unit {A : D} {A' : D'} {U : C} {U' : C'} (u : A' ⟶ eD.obj A)
    (pU : U ⟶ L.obj A) (pU' : U' ⟶ L'.obj A') (uX : U' ⟶ eC.obj U)
    (hu : pU' ≫ L'.map u ≫ αL.inv.app A = uX ≫ eC.map pU) (i : ℕ) (N : C)
    (hN : ∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero ((R'.rightDerived q).obj (eC.obj N))) (m : ℕ)
    (x : Ext A ((R.rightDerived i).obj N) m) :
    (Ext.mk₀ pU').comp (lerayRowEquiv adj' A' i (eC.obj N) hN' m (((Ext.mk₀ u).comp (x.mapExactFunctor eD)
        (zero_add m)).comp (Ext.mk₀ (bcMorGen R R' eC eD αR.hom i N)) (add_zero m))) (zero_add (m + i)) =
      (Ext.mk₀ uX).comp (((Ext.mk₀ pU).comp (lerayRowEquiv adj A i N hN m x) (zero_add (m + i))).mapExactFunctor eC)
        (zero_add (m + i)) := by
  rw [Ext.comp_assoc_of_third_deg_zero, lerayRowEquiv_transport_bc adj adj' eC eD αL αR hε u i N hN hN' m x, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, hu]

include hε in
/-- **The Leray transport with unit isomorphisms**, in the shape of `lerayPushEquiv`. -/
theorem lerayRowEquiv_transport_iso {A : D} {A' : D'} {U : C} {U' : C'} (u : A' ⟶ eD.obj A)
    (pU : U ≅ L.obj A) (pU' : U' ≅ L'.obj A') (uX : U' ⟶ eC.obj U)
    (hu : L'.map u ≫ αL.inv.app A ≫ eC.map pU.inv = pU'.inv ≫ uX) (i : ℕ) (N : C)
    (hN : ∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero ((R'.rightDerived q).obj (eC.obj N))) (m : ℕ)
    (x : Ext A ((R.rightDerived i).obj N) m) :
    ((lerayRowEquiv adj' A' i (eC.obj N) hN' m).trans (extIsoLeft pU' (eC.obj N) (m + i)))
        (((Ext.mk₀ u).comp (x.mapExactFunctor eD) (zero_add m)).comp
          (Ext.mk₀ (bcMorGen R R' eC eD αR.hom i N)) (add_zero m)) =
      (Ext.mk₀ uX).comp ((((lerayRowEquiv adj A i N hN m).trans (extIsoLeft pU N (m + i))) x).mapExactFunctor eC)
        (zero_add (m + i)) := by
  have hu' : pU'.hom ≫ L'.map u ≫ αL.inv.app A = uX ≫ eC.map pU.hom := by
    rw [← cancel_mono (eC.map pU.inv)]
    simp only [Category.assoc, hu, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, extIsoLeft_apply, extIsoLeft_apply]
  exact lerayRowEquiv_transport_unit adj adj' eC eD αL αR hε u pU.hom pU'.hom uX hu' i N hN hN' m x

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_LerD =====
section

/-!
# S4-EtArith-A, part P5b(iv): `lerayPushEquiv` along an isomorphism square

For an isomorphism square `h' ≫ ιY = ιX ≫ h` (`ιX`, `ιY` isomorphisms), **`lerayPushEquiv_transport`**:
`lerayPushEquiv h' (bcMorSq ∘ ιY^* x) = ιX^* (lerayPushEquiv h x)`, where `ιY^* x` is the composite
`mk₀ (pullUnit ιY) ∘ x.mapExactFunctor (pull ιY)` (= `extPullEquiv_apply`) and `bcMorSq ∘ -` is `Hmap`.
One instance of the generic `lerayRowEquiv_transport_iso` (`Def_RP_EtArith_A_LerC`) with `sqQ_unit`.

Kernel cost note (kb/lean_kernel_H_hasext_unfolded.md): the statement is written with `lerayRowEquiv`/`extIsoLeft`
(the body of `lerayPushEquiv`) and `x : Ext`, not with `lerayPushEquiv` and `x : H`: every `H`-typed additive term
makes the kernel compare `HasExt` with the unfolded type of `H._proof_8` (about 17 s per scheme; the `H` form of this
statement costs 65 user-s, this form 9). Consumers with `x : H` rewrite with it after `rw [lerayPushEquiv]`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]
variable {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
  (w : h' ≫ ιY = ιX ≫ h) [IsIso ιX] [IsIso ιY]

/-- **`lerayPushEquiv` along an isomorphism square**, in the unfolded form
`lerayPushEquiv h N i hN m = (lerayRowEquiv (pullAdj h Λ) (unitSh Λ Y) i N hN m).trans (extIsoLeft (pullUnit Λ h) N _)`
(by definition) and with `x : Ext` (the synthesized `HasExt` instance, not `H`'s; see the module doc). -/
theorem lerayPushEquiv_transport (N : EtSh Λ X) (i : ℕ)
    (hN : ∀ q : ℕ, q ≠ i → IsZero (((push h Λ).rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero (((push h' Λ).rightDerived q).obj ((pull ιX Λ).obj N))) (m : ℕ)
    (x : Ext.{u} (unitSh Λ Y) (((push h Λ).rightDerived i).obj N) m) :
    haveI : PreservesLimitsOfSize (push h Λ) := (pullAdj h Λ).rightAdjoint_preservesLimits
    haveI : PreservesFiniteLimits (push h Λ) := inferInstance
    haveI : PreservesLimitsOfSize (push h' Λ) := (pullAdj h' Λ).rightAdjoint_preservesLimits
    haveI : PreservesFiniteLimits (push h' Λ) := inferInstance
    ((lerayRowEquiv (pullAdj h' Λ) (unitSh Λ Ys) i ((pull ιX Λ).obj N) hN' m).trans
        (extIsoLeft (pullUnit Λ h') ((pull ιX Λ).obj N) (m + i)))
        (((Ext.mk₀ (pullUnit Λ ιY).hom).comp (x.mapExactFunctor (pull ιY Λ)) (zero_add m)).comp
          (Ext.mk₀ (bcMorSq Λ ιX ιY h h' w i N)) (add_zero m)) =
      (Ext.mk₀ (pullUnit Λ ιX).hom).comp ((((lerayRowEquiv (pullAdj h Λ) (unitSh Λ Y) i N hN m).trans
        (extIsoLeft (pullUnit Λ h) N (m + i))) x).mapExactFunctor (pull ιX Λ)) (zero_add (m + i)) :=
  haveI : PreservesLimitsOfSize (push h Λ) := (pullAdj h Λ).rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits (push h Λ) := inferInstance
  haveI : PreservesLimitsOfSize (push h' Λ) := (pullAdj h' Λ).rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits (push h' Λ) := inferInstance
  lerayRowEquiv_transport_iso (pullAdj h Λ) (pullAdj h' Λ) (pull ιX Λ) (pull ιY Λ)
    (Mate.sqQ ιX ιY h h' w).symm (asIso (bcCell Λ ιX ιY h h' w)) (bcCell_counit Λ ιX ιY h h' w)
    (pullUnit Λ ιY).hom (pullUnit Λ h) (pullUnit Λ h') (pullUnit Λ ιX).hom (sqQ_unit Λ ιX ιY h h' w)
    i N hN hN' m x

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_LerN =====
section

/-!
# S4-EtArith-A, part P5e (step E2): `lerayPushEquiv` is natural in `N`

**`lerayPushE_nat`**: `L_{N'}(x ∘ R^i h_*(f)) = L_N(x) ∘ f` for `f : N ⟶ N'`, where `L_N` is the body of
`lerayPushEquiv h N i` (`lerayRowEquiv` then `extIsoLeft (pullUnit h)`), stated with `x : Ext` like
`lerayPushEquiv_transport` (kb/lean_kernel_H_hasext_unfolded.md).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

theorem lerayPushE_nat {X Y : Scheme.{u}} (h : X ⟶ Y) {N N' : EtSh Λ X} (f : N ⟶ N') (i : ℕ)
    (hN : ∀ q : ℕ, q ≠ i → IsZero (((push h Λ).rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero (((push h Λ).rightDerived q).obj N')) (m : ℕ)
    (x : Ext.{u} (unitSh Λ Y) (((push h Λ).rightDerived i).obj N) m) :
    haveI : PreservesLimitsOfSize (push h Λ) := (pullAdj h Λ).rightAdjoint_preservesLimits
    haveI : PreservesFiniteLimits (push h Λ) := inferInstance
    ((lerayRowEquiv (pullAdj h Λ) (unitSh Λ Y) i N' hN' m).trans (extIsoLeft (EtMV.pullUnit Λ h) N' (m + i)))
        (x.comp (Ext.mk₀ (((push h Λ).rightDerived i).map f)) (add_zero m)) =
      ((((lerayRowEquiv (pullAdj h Λ) (unitSh Λ Y) i N hN m).trans (extIsoLeft (EtMV.pullUnit Λ h) N (m + i))) x).comp
        (Ext.mk₀ f) (add_zero (m + i))) := by
  haveI : PreservesLimitsOfSize (push h Λ) := (pullAdj h Λ).rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits (push h Λ) := inferInstance
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, lerayRowEquiv_nat, extIsoLeft_apply, extIsoLeft_apply,
    Ext.comp_assoc_of_third_deg_zero]

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArAw =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5a): `Hiso` in `Ext` form

* `Hiso_eq_compA`: `Hiso Λ e n x = x.comp (Ext.mk₀ e.hom) _` (argument an `Ext` with the synthesized instances).

`lerayPushEquiv_applyA` lives in `Def_RP_EtArith_A_ArAp` (file split for the 60 user-s rule).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section Aw

/-! `A`-world rewrite lemma: the argument is an `Ext` with synthesized instances; the `H`-instance junction is paid
here once, generically (kb/lean_kernel_H_hasext_unfolded.md). -/

theorem Hiso_eq_compA {X : Scheme.{u}} {F G : EtSh Λ X} (e : F ≅ G) (n : ℕ)
    (x : Ext.{u} (unitSh Λ X) F n) : Hiso Λ e n x = x.comp (Ext.mk₀ e.hom) (add_zero n) := by
  rw [Hiso_eq_Hmap, Hmap_apply]

end Aw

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

/-- The morphism identity behind `hcUniv_arithHc` (category level). -/
theorem hcUniv_mor (A : WeilSh Λ d.eX) :
    (c.ext Λ).map ((pull d.eX.hom Λ).map (cutUnivIso A.G).hom ≫ (cutUnivIso ((pull d.eX.hom Λ).obj A.G)).inv) ≫
        (c.ext Λ).map ((cutUnivIso ((pull d.eX.hom Λ).obj A.G)).hom ≫ A.φ.hom) =
      (c.ext Λ).map ((pull d.eX.hom Λ).map (cutUnivIso A.G).hom) ≫ (c.ext Λ).map A.φ.hom := by
  simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

end ArHU

end RamanujanPetersson.EtArithA

end

end


