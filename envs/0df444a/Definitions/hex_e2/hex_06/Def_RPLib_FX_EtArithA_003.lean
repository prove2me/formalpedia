-- Prove2me | Definitions.hex_e2.hex_06.Def_RPLib_FX_EtArithA_003
-- name    : RPLib_FX_EtArithA_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:12:27.200971+00:00
-- url     : https://prove2.me/theorems/e206d057-ef2a-5710-942d-4ddf3d5fae47
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 003
-- statement:
--   File 003 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_PasteH`: Horizontal pasting of base change cells and vertical pasting of extension-by-zero cells
--   * `S4.Def_RP_EtArith_A_KsClA`: S4-EtArith-A, part KEY-SIGMA (closed A): the derived closed core of `closedKeyIso` and its σ-square
--   * `S4.Def_RP_EtArith_A_KsClB`: S4-EtArith-A, part KEY-SIGMA (closed B): the σ-square of `closedKeyIso` (generic in the schemes)
--   * `S4.Def_RP_EtArith_A_KsBrA`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step A): `closedKeyIso` as a `keyShape`
--   * `S4.Def_RP_EtArith_A_KsRdp`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step R): `rightDerivedPushIso` is `rdpGen`
--   * `S4.Def_RP_EtArith_A_OkC`: S4-EtArith-A, part KEY-SIGMA (face C): the outer cube of `openKeyIso`
--   * `S4.Def_RP_EtArith_A_PpSq`: S4-EtArith-A, part KEY-SIGMA (face C, closed piece): `pullPushSq` is a base change cell
--   * `S4.Def_RP_EtArith_A_PlSq`: S4-EtArith-A, part KEY-SIGMA (face C, open piece, conjugates): the cell `plsqN`
--   * `S4.Def_RP_EtArith_A_PrSqU`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): statement-level unfoldings with variable pieces
--   * `S4.Def_RP_EtArith_A_PrSqG`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c generic): an iso-square tail of a base change morphism
--   * `S4.Def_RP_EtArith_A_OkF`: S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in aligned formula form
--   * `S4.Def_RP_EtArith_A_LshCo`: S4-EtArith-A, part KEY-SIGMA (face B): the counit of `j_! ⊣ j^*` under an isomorphism square
--   * `S4.Def_RP_EtArith_A_KsDat`: S4-EtArith-A, part KEY-SIGMA: the concrete σ-data of `keySigma`
--   * `S4.Def_RP_EtLeray_TrD`: S4-EtLeray, part 26: `rowEquiv` and `lerayRowEquiv` under transport
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_3e.hex_a5.Def_RPLib_FX_EtArithA_001

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 003

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_PasteH`: Horizontal pasting of base change cells and vertical pasting of extension-by-zero cells
* `S4.Def_RP_EtArith_A_KsClA`: S4-EtArith-A, part KEY-SIGMA (closed A): the derived closed core of `closedKeyIso` and its σ-square
* `S4.Def_RP_EtArith_A_KsClB`: S4-EtArith-A, part KEY-SIGMA (closed B): the σ-square of `closedKeyIso` (generic in the schemes)
* `S4.Def_RP_EtArith_A_KsBrA`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step A): `closedKeyIso` as a `keyShape`
* `S4.Def_RP_EtArith_A_KsRdp`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step R): `rightDerivedPushIso` is `rdpGen`
* `S4.Def_RP_EtArith_A_OkC`: S4-EtArith-A, part KEY-SIGMA (face C): the outer cube of `openKeyIso`
* `S4.Def_RP_EtArith_A_PpSq`: S4-EtArith-A, part KEY-SIGMA (face C, closed piece): `pullPushSq` is a base change cell
* `S4.Def_RP_EtArith_A_PlSq`: S4-EtArith-A, part KEY-SIGMA (face C, open piece, conjugates): the cell `plsqN`
* `S4.Def_RP_EtArith_A_PrSqU`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): statement-level unfoldings with variable pieces
* `S4.Def_RP_EtArith_A_PrSqG`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c generic): an iso-square tail of a base change morphism
* `S4.Def_RP_EtArith_A_OkF`: S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in aligned formula form
* `S4.Def_RP_EtArith_A_LshCo`: S4-EtArith-A, part KEY-SIGMA (face B): the counit of `j_! ⊣ j^*` under an isomorphism square
* `S4.Def_RP_EtArith_A_KsDat`: S4-EtArith-A, part KEY-SIGMA: the concrete σ-data of `keySigma`
* `S4.Def_RP_EtLeray_TrD`: S4-EtLeray, part 26: `rowEquiv` and `lerayRowEquiv` under transport
-/

set_option autoImplicit false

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

theorem pushCompIso'_hom_sec {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (e : gf = g ≫ f)
    (Q : EtSh Λ A) (φ : (push f Λ).obj ((push g Λ).obj Q) ⟶ (push gf Λ).obj Q)
    (hφ : φ = (pushCompIso' Λ g f gf e).hom.app Q) (U : C.Etale)
    (s : ((push g Λ).obj Q).obj.obj (op ((etPull f).obj U))) :
    (φ.hom.app (op U)).hom s = (Q.obj.map (etPullCompHom' g f gf e U).op).hom s := by
  subst hφ e
  have h0 : (pushCompIso' Λ g f (g ≫ f) rfl).hom = (pushCompIso Λ g f).hom := by
    simp [pushCompIso', RamanujanPetersson.EtLeray.pushCongr]
  rw [h0]
  exact (pushCompIso_hom_sec g f Q U s).trans
    (map_congr_apply _ (by rw [etPullCompHom', etPullCongr_rfl, Category.id_comp]) _)

section PasteH

variable {X Y W Xs Ys Ws : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (ιW : Ws ⟶ W)
  (h₁ : X ⟶ Y) (h₂ : Y ⟶ W) (h₁' : Xs ⟶ Ys) (h₂' : Ys ⟶ Ws)
  (w₁ : h₁' ≫ ιY = ιX ≫ h₁) (w₂ : h₂' ≫ ιW = ιY ≫ h₂)
  (h : X ⟶ W) (h' : Xs ⟶ Ws) (e : h = h₁ ≫ h₂) (e' : h' = h₁' ≫ h₂') (w : h' ≫ ιW = ιX ≫ h)

/-- **Horizontal pasting of base change cells** (along the push direction). -/
theorem bcCell_pasteH (G : EtSh Λ X) :
    CategoryStruct.comp (X := (pull ιW Λ).obj ((push h₂ Λ).obj ((push h₁ Λ).obj G)))
        (Y := (push h₂' Λ).obj ((pull ιY Λ).obj ((push h₁ Λ).obj G)))
        (Z := (push h' Λ).obj ((pull ιX Λ).obj G))
      ((bcCell Λ ιY ιW h₂ h₂' w₂).app ((push h₁ Λ).obj G))
      (CategoryStruct.comp (X := (push h₂' Λ).obj ((pull ιY Λ).obj ((push h₁ Λ).obj G)))
          (Y := (push h₂' Λ).obj ((push h₁' Λ).obj ((pull ιX Λ).obj G)))
          (Z := (push h' Λ).obj ((pull ιX Λ).obj G))
        ((push h₂' Λ).map (X := (pull ιY Λ).obj ((push h₁ Λ).obj G)) (Y := (push h₁' Λ).obj ((pull ιX Λ).obj G))
          ((bcCell Λ ιX ιY h₁ h₁' w₁).app G))
        ((pushCompIso' Λ h₁' h₂' h' e').hom.app ((pull ιX Λ).obj G))) =
    CategoryStruct.comp (X := (pull ιW Λ).obj ((push h₂ Λ).obj ((push h₁ Λ).obj G)))
        (Y := (pull ιW Λ).obj ((push h Λ).obj G)) (Z := (push h' Λ).obj ((pull ιX Λ).obj G))
      ((pull ιW Λ).map (X := (push h₂ Λ).obj ((push h₁ Λ).obj G)) (Y := (push h Λ).obj G)
        ((pushCompIso' Λ h₁ h₂ h e).hom.app G))
      ((bcCell Λ ιX ιW h h' w).app G) := by
  refine pull_hom_ext ιW (fun V x => ?_)
  rw [sh_comp_apply, sh_comp_apply, sh_comp_apply]
  rw [bcCell_pbSecN ιY ιW h₂ h₂' w₂ ((push h₁ Λ).obj G) _ rfl]
  rw [push_map_app_apply (Q := (pull ιY Λ).obj ((push h₁ Λ).obj G)) (Q' := (push h₁' Λ).obj ((pull ιX Λ).obj G))
    h₂' ((bcCell Λ ιX ιY h₁ h₁' w₁).app G)]
  rw [natApplyP (F := (pull ιY Λ).obj ((push h₁ Λ).obj G)) (G := (push h₁' Λ).obj ((pull ιX Λ).obj G))
    ((bcCell Λ ιX ιY h₁ h₁' w₁).app G)]
  rw [bcCell_pbSecN ιX ιY h₁ h₁' w₁ G _ rfl]
  rw [push_obj_map_apply h₁' ((pull ιX Λ).obj G)]
  rw [pushCompIso'_hom_sec h₁' h₂' h' e' ((pull ιX Λ).obj G) _ rfl]
  rw [← pbSec_natural]
  rw [pushCompIso'_hom_sec h₁ h₂ h e G _ rfl]
  rw [bcCell_pbSecN ιX ιW h h' w G _ rfl]
  rw [pbSec_restrict]
  rw [← mapO_comp_apply, ← mapO_comp_apply, ← mapO_comp_apply]
  refine map_congr_apply _ ?_ _
  simpa only [Category.assoc] using site_pasteH ιX ιY ιW h₁ h₂ h₁' h₂' w₁ w₂ h h' e e' w V

end PasteH

section LshPaste

end LshPaste

section CubeJ

end CubeJ

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsClA =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (closed A): the derived closed core of `closedKeyIso` and its σ-square

For closed immersions `ι : A ⟶ A'`, `i : Z ⟶ P` with `ι ≫ g' = g ≫ i`, `core2 ι g' g i w q Y` is the derived
core of `closedKeyIso`, `R^q g'_* (ι_* Y) ≅ R^q (g ≫ i)_* Y ≅ R^q (g ⋙ i) Y ≅ i_* R^q g_* Y` (KsGenC `coreGen` at
the push functors: `rightDerivedPushIso`, `rderIso`, `rderCompExactIso`). **`core2_inv_eq`**: it is inverse to
the base change morphism `bcMorGen` of the push square; **`core2_natural`**; **`core2_sigma`** /
**`core2_sigma_hom`**: under any map of such data (`sA, sA', sZ, sP` with commuting squares, e.g. a
σ-structure) it commutes with the base change morphisms `bcMorSq` and the closed cells `bcCell` (KsGenB
`bcCube` with the cell identity `core2_cell` from two horizontal pastings `bcCell_pasteH`).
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

variable {A A' Z P A₁ A₁' Z₁ P₁ : Scheme.{u}}
  (ι : A ⟶ A') [IsClosedImmersion ι] (g' : A' ⟶ P) (g : A ⟶ Z) (i : Z ⟶ P) [IsClosedImmersion i]
  (w : ι ≫ g' = g ≫ i)
  (ι₁ : A₁ ⟶ A₁') [IsClosedImmersion ι₁] (g₁' : A₁' ⟶ P₁) (g₁ : A₁ ⟶ Z₁) (i₁ : Z₁ ⟶ P₁)
  [IsClosedImmersion i₁] (w₁ : ι₁ ≫ g₁' = g₁ ≫ i₁)
  (sA : A₁ ⟶ A) (sA' : A₁' ⟶ A') (sZ : Z₁ ⟶ Z) (sP : P₁ ⟶ P)
  (wι : ι₁ ≫ sA' = sA ≫ ι) (wg' : g₁' ≫ sP = sA' ≫ g') (wg : g₁ ≫ sZ = sA ≫ g) (wi : i₁ ≫ sP = sZ ≫ i)

/-- **The derived closed core of `closedKeyIso`** (KsGenC `coreGen` at the push functors). -/
def core2 (q : ℕ) (Y : EtSh Λ A) :
    ((push g' Λ).rightDerived q).obj ((push ι Λ).obj Y) ≅ (push i Λ).obj (((push g Λ).rightDerived q).obj Y) :=
  coreGen (push ι Λ) (push i Λ) (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [w])) (pushCompIso Λ g i) q Y

/-- **The derived closed core is inverse to a `bcMorGen`** (KsGenC `coreGen_inv`). -/
theorem core2_inv_eq (q : ℕ) (Y : EtSh Λ A) :
    (core2 ι g' g i w q Y).inv =
      bcMorGen (push g Λ) (push g' Λ) (push ι Λ) (push i Λ)
        ((pushCompIso Λ g i).hom ≫ (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [w])).inv) q Y :=
  have : ∀ {S T : Scheme.{u}} (f : S ⟶ T), PreservesFiniteLimits (push f Λ) := fun f =>
    have : PreservesLimitsOfSize (push f Λ) := (pullAdj f Λ).rightAdjoint_preservesLimits
    inferInstance
  coreGen_inv (push ι Λ) (push i Λ) (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [w])) (pushCompIso Λ g i) q Y

/-- The derived core is natural (it is inverse to a `bcMorGen`). -/
theorem core2_natural (q : ℕ) {Y Y' : EtSh Λ A} (f : Y ⟶ Y') :
    (core2 ι g' g i w q Y).hom ≫ (push i Λ).map (((push g Λ).rightDerived q).map f) =
      ((push g' Λ).rightDerived q).map ((push ι Λ).map f) ≫ (core2 ι g' g i w q Y').hom := by
  have h : (push i Λ).map (((push g Λ).rightDerived q).map f) ≫ (core2 ι g' g i w q Y').inv =
      (core2 ι g' g i w q Y).inv ≫ ((push g' Λ).rightDerived q).map ((push ι Λ).map f) := by
    rw [core2_inv_eq, core2_inv_eq]
    exact bcMorGen_natural _ _ _ _ _ q f
  rw [Iso.comp_inv_eq] at h
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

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

end Paste

section PreCore

open Abelian

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

end PreCore

section Gen

variable {Nn A A' Z P : Scheme.{u}} (iP : Nn ⟶ A) (ι : A ⟶ A') [IsClosedImmersion ι] (pi : Nn ⟶ A')
  (hc : iP ≫ ι = pi) (g' : A' ⟶ P) (g : A ⟶ Z) (i : Z ⟶ P) [IsClosedImmersion i] (w : ι ≫ g' = g ≫ i)

/-- `closedKeyIso` with all schemes and maps as variables. -/
def closedGen (q : ℕ) (N0 : EtSh Λ Nn) :
    ((push g' Λ).rightDerived q).obj ((push pi Λ).obj N0) ≅
      (push i Λ).obj (((push g Λ).rightDerived q).obj ((push iP Λ).obj N0)) :=
  preCore (push ι Λ) (push i Λ) (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [w])) (pushCompIso Λ g i) q
    ((push iP Λ).obj N0) (phiC iP ι pi hc N0)

theorem closedGen_hom (q : ℕ) (N0 : EtSh Λ Nn) :
    (closedGen iP ι pi hc g' g i w q N0).hom =
      ((push g' Λ).rightDerived q).map (phiC iP ι pi hc N0).hom ≫ (core2 ι g' g i w q ((push iP Λ).obj N0)).hom :=
  preCore_hom (push ι Λ) (push i Λ) (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [w])) (pushCompIso Λ g i) q
    ((push iP Λ).obj N0) (phiC iP ι pi hc N0)

/-- `closedGen` is natural in the sheaf. -/
theorem closedGen_natural (q : ℕ) {N0 N0' : EtSh Λ Nn} (f : N0 ⟶ N0') :
    (closedGen iP ι pi hc g' g i w q N0).hom ≫
        (push i Λ).map (((push g Λ).rightDerived q).map ((push iP Λ).map f)) =
      ((push g' Λ).rightDerived q).map ((push pi Λ).map f) ≫ (closedGen iP ι pi hc g' g i w q N0').hom :=
  natural_paste ((push g' Λ).rightDerived q) (push i Λ) (closedGen_hom iP ι pi hc g' g i w q N0)
    (closedGen_hom iP ι pi hc g' g i w q N0') (core2_natural ι g' g i w q ((push iP Λ).map f))
    (phiC_natural iP ι pi hc f)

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

end Shape

universe u

variable {Λ : Type u} [CommRing Λ]
variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **`closedKeyIso` is a `keyShape`.** -/
theorem closedKeyIso_eqT (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    closedKeyIso c0 d q F =
      keyShape (push (iD c0 d) Λ) (push d.i Λ) q (X := ((c0.prod d).ext Λ).obj F) (midSh c0 d F)
        ((pushCongr (Λ := Λ) (iP_comp c0 d)).symm.app ((lsh (prodJ c0 d) Λ).obj F) ≪≫
          (pushCompIso Λ (iP c0 d) (iD c0 d)).symm.app ((lsh (prodJ c0 d) Λ).obj F))
        (rightDerivedPushIso (iD c0 d) _ _ (iD_snd c0 d) q _) (pushCompIso Λ (prZ c0 d) d.i) :=
  rfl

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsRdp =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (closed bridge, step R): `rightDerivedPushIso` is `rdpGen`

**`rdp_eq`**: EtCompact's `rightDerivedPushIso` is KsGenC's `rdpGen` at the push functors (`rfl`).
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

/-- `rightDerivedPushIso` is `rdpGen` at the push functors. -/
theorem rdp_eq {P P' B : Scheme.{u}} (ι : P ⟶ P') [IsClosedImmersion ι] (g' : P' ⟶ B) (g : P ⟶ B)
    (h : ι ≫ g' = g) (n : ℕ) (Y : EtSh Λ P) :
    rightDerivedPushIso ι g' g h n Y = rdpGen (push ι Λ) (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [h])) n Y :=
  rfl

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

section OkCube

variable {PZ Z PY Y PZ₁ Z₁ PY₁ Y₁ : Scheme.{u}}
  {hZ : PZ ⟶ Z} {hY : PY ⟶ Y} {jP : PY ⟶ PZ} {j : Y ⟶ Z}
  {hZ₁ : PZ₁ ⟶ Z₁} {hY₁ : PY₁ ⟶ Y₁} {jP₁ : PY₁ ⟶ PZ₁} {j₁ : Y₁ ⟶ Z₁}
  {sPZ : PZ₁ ⟶ PZ} {sZ : Z₁ ⟶ Z} {sPY : PY₁ ⟶ PY} {sY : Y₁ ⟶ Y}
  (wβ : hY ≫ j = jP ≫ hZ) (wβ₁ : hY₁ ≫ j₁ = jP₁ ≫ hZ₁) (wγ : hZ₁ ≫ sZ = sPZ ≫ hZ)
  (wγ' : hY₁ ≫ sY = sPY ≫ hY) (wd : sY ≫ j = j₁ ≫ sZ) (wc : sPY ≫ jP = jP₁ ≫ sPZ)

/-- **The outer cube of `openKeyIso`**: the derived base change morphisms commute with the σ-structure. -/
theorem okCube (q : ℕ) (Y : EtSh Λ PZ) :
    (sqQ j₁ j sZ sY wd).hom.app (((push hZ Λ).rightDerived q).obj Y) ≫
        (pull j₁ Λ).map (bcMorSq Λ sPZ sZ hZ hZ₁ wγ q Y) ≫
        bcMorSq Λ jP₁ j₁ hZ₁ hY₁ wβ₁ q ((pull sPZ Λ).obj Y) =
      (pull sY Λ).map (bcMorSq Λ jP j hZ hY wβ q Y) ≫ bcMorSq Λ sPY sY hY hY₁ wγ' q ((pull jP Λ).obj Y) ≫
        ((push hY₁ Λ).rightDerived q).map ((sqQ jP₁ jP sPZ sPY wc).hom.app Y) :=
  bcCube (Sc := pull sPZ Λ) (Sd := pull sZ Λ) (Sc' := pull sPY Λ) (Sd' := pull sY Λ)
    (bcCell Λ jP j hZ hY wβ) (bcCell Λ jP₁ j₁ hZ₁ hY₁ wβ₁) (bcCell Λ sPZ sZ hZ hZ₁ wγ)
    (bcCell Λ sPY sY hY hY₁ wγ') (sqQ jP₁ jP sPZ sPY wc).hom (sqQ j₁ j sZ sY wd).hom
    (okCell wβ wβ₁ wγ wγ' wd wc) q Y

end OkCube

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

variable {Z P P' W : Scheme.{u}} {f : Z ⟶ P} [IsClosedImmersion f] {g : P' ⟶ P} {a : W ⟶ Z} {b : W ⟶ P'}

/-- A base change cell assembled from invertible unit and counit is the cell (generic). -/
theorem bc_asIso_eq {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) (G : EtSh Λ X)
    [IsIso ((pullAdj h' Λ).unit.app ((pull ιY Λ).obj ((push h Λ).obj G)))]
    [IsIso ((pullAdj h Λ).counit.app G)] :
    (asIso ((pullAdj h' Λ).unit.app ((pull ιY Λ).obj ((push h Λ).obj G))) ≪≫
      (push h' Λ).mapIso ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).app ((push h Λ).obj G) ≪≫
        (pull ιX Λ).mapIso (asIso ((pullAdj h Λ).counit.app G)))).hom =
      (bcCell Λ ιX ιY h h' w).app G := by
  rw [bcCell_app]; rfl

/-- `closedBC` unfolded (the `haveI` instances inlined). -/
theorem closedBC_eq (M : EtSh Λ Z) :
    closedBC f g M = (haveI := isIso_unit_closedBC f g M
  haveI := isIso_closed_counit Λ f
  asIso ((pullAdj (pullback.snd f g) Λ).unit.app ((pull g Λ).obj ((push f Λ).obj M))) ≪≫
    (push (pullback.snd f g) Λ).mapIso
      ((Mate.sqQ (Λ := Λ) (pullback.fst f g) g f (pullback.snd f g) pullback.condition.symm).app
          ((push f Λ).obj M) ≪≫
        (pull (pullback.fst f g) Λ).mapIso (asIso ((pullAdj f Λ).counit.app M)))) := by
  unfold closedBC; rfl

/-- `closedBC` is the canonical base change cell. -/
theorem closedBC_hom_eq (M : EtSh Λ Z) :
    (closedBC f g M).hom =
      (bcCell Λ (pullback.fst f g) g f (pullback.snd f g) pullback.condition.symm).app M := by
  rw [closedBC_eq]
  have := isIso_unit_closedBC f g M
  have := isIso_closed_counit Λ f
  exact bc_asIso_eq _ _ _ _ _ M

end PpSq

section PpSqGen

variable {Z P P' W Q : Scheme.{u}} {f : Z ⟶ P} {g : P' ⟶ P} {a : W ⟶ Z} {b : W ⟶ P'}
  (p1 : Q ⟶ Z) (p2 : Q ⟶ P') (w0 : p2 ≫ g = p1 ≫ f)

/-- The site identity behind `pullPushSq_hom_eq`. -/
theorem ppsq_site (e : W ⟶ Q) (hs : e ≫ p2 = b) (hf : e ≫ p1 = a)
    (w : b ≫ g = a ≫ f) (V : P.Etale) :
    (etPullCongr hs.symm ((etPull g).obj V) ≫ (etPullCompIso e (p2)).hom.app ((etPull g).obj V) ≫
      (etPull e).map (bcSite p1 g f p2 w0 V)) ≫
      (etPullCompIso e (p1)).inv.app ((etPull f).obj V) ≫ etPullCongr hf ((etPull f).obj V) =
    bcSite a g f b w V := by
  refine etPull2_ext_r a f ?_
  rw [bcSite_fst_r a g f b w V (𝟙 _)]
  simp only [etLeft_comp, Category.assoc, etPullCongr_left_fst_r, etPullCompIso_inv_fst_r, map_left_fst_r,
    bcSite_fst_r, etPullCompIso_hom_fst_fst_r]

/-- Generic section computation behind `pullPushSq_hom_eq` (all components abstract). -/
theorem ppsq_sec_gen (M : EtSh Λ Z) (e : W ⟶ Q) (hs : e ≫ p2 = b)
    (hf : e ≫ p1 = a) (w : b ≫ g = a ≫ f)
    (A : (pull g Λ).obj ((push f Λ).obj M) ⟶ (push (p2) Λ).obj ((pull (p1) Λ).obj M))
    (hA : ∀ (V : P.Etale) (x : ((push f Λ).obj M).obj.obj (op V)),
      (A.hom.app (op ((etPull g).obj V))).hom (pbSec g x) =
        ((((pull (p1) Λ).obj M).obj.map
          (bcSite p1 g f p2 w0 V).op).hom
            (pbSec (p1) (V := (etPull f).obj V) x)))
    (U1 : (pull (p1) Λ).obj M ⟶
      (push e Λ).obj ((pull e Λ).obj ((pull (p1) Λ).obj M)))
    (hU1 : ∀ (T : (Q).Etale) (s : ((pull (p1) Λ).obj M).obj.obj (op T)),
      (U1.hom.app (op T)).hom s = pbSec e s)
    (P1 : (push (p2) Λ).obj ((push e Λ).obj ((pull e Λ).obj ((pull (p1) Λ).obj M))) ⟶
      (push (e ≫ p2) Λ).obj ((pull e Λ).obj ((pull (p1) Λ).obj M)))
    (hP1 : ∀ (U : P'.Etale)
      (s : ((push e Λ).obj ((pull e Λ).obj ((pull (p1) Λ).obj M))).obj.obj
        (op ((etPull (p2)).obj U))),
      (P1.hom.app (op U)).hom s =
        (((pull e Λ).obj ((pull (p1) Λ).obj M)).obj.map
          (X := op ((etPull e).obj ((etPull (p2)).obj U)))
          (Y := op ((etPull (e ≫ p2)).obj U))
          ((etPullCompIso e (p2)).hom.app U).op).hom s)
    (C : (push (e ≫ p2) Λ).obj ((pull e Λ).obj ((pull (p1) Λ).obj M)) ⟶
      (push b Λ).obj ((pull e Λ).obj ((pull (p1) Λ).obj M)))
    (hC : ∀ (U : P'.Etale)
      (s : ((pull e Λ).obj ((pull (p1) Λ).obj M)).obj.obj
        (op ((etPull (e ≫ p2)).obj U))),
      (C.hom.app (op U)).hom s =
        (((pull e Λ).obj ((pull (p1) Λ).obj M)).obj.map (etPullCongr hs.symm U).op).hom s)
    (D : (pull e Λ).obj ((pull (p1) Λ).obj M) ⟶ (pull (e ≫ p1) Λ).obj M)
    (hD : ∀ {V : Z.Etale} {Zt : W.Etale} (a' : Zt ⟶ (etPull e).obj ((etPull (p1)).obj V))
      (x : M.obj.obj (op V)),
      (D.hom.app (op Zt)).hom ((((pull e Λ).obj ((pull (p1) Λ).obj M)).obj.map a'.op).hom
        (pbSec e (pbSec (p1) x))) =
      ((((pull (e ≫ p1) Λ).obj M).obj.map
        (a' ≫ (etPullCompIso e (p1)).inv.app V).op).hom (pbSec (e ≫ p1) x)))
    (E : (pull (e ≫ p1) Λ).obj M ⟶ (pull a Λ).obj M)
    (hE : ∀ {T : Z.Etale} {Zt : W.Etale} (a' : Zt ⟶ (etPull (e ≫ p1)).obj T) (x : M.obj.obj (op T)),
      (E.hom.app (op Zt)).hom ((((pull (e ≫ p1) Λ).obj M).obj.map a'.op).hom
        (pbSec (e ≫ p1) x)) =
      ((((pull a Λ).obj M).obj.map (a' ≫ etPullCongr hf T).op).hom (pbSec a x)))
    (V : P.Etale) (x : ((push f Λ).obj M).obj.obj (op V)) :
    ((A ≫ (push (p2) Λ).map U1 ≫ P1 ≫ C ≫ (push b Λ).map (D ≫ E)).hom.app
      (op ((etPull g).obj V))).hom (pbSec g x) =
      ((((pull a Λ).obj M).obj.map (bcSite a g f b w V).op).hom (pbSec a (V := (etPull f).obj V) x)) := by
  calc _ = ((D ≫ E).hom.app (op ((etPull b).obj ((etPull g).obj V)))).hom
        ((((pull e Λ).obj ((pull (p1) Λ).obj M)).obj.map
          (etPullCongr hs.symm ((etPull g).obj V) ≫
            (etPullCompIso e (p2)).hom.app ((etPull g).obj V) ≫
            (etPull e).map (bcSite p1 g f p2 w0 V)).op).hom
          (pbSec e (pbSec (p1) (V := (etPull f).obj V) x))) := by
          refine (sh_comp_apply_of A _ _ _ _ (hA V x)).trans ?_
          refine (sh_comp_apply_of _ _ _ _ _ ((push_map_sec _ U1 _ _).trans (hU1 _ _))).trans ?_
          refine (sh_comp_apply_of P1 _ _ _ _ (hP1 _ _)).trans ?_
          refine (sh_comp_apply_of C _ _ _ _ (hC _ _)).trans ?_
          refine (push_map_sec b (D ≫ E) _ _).trans ?_
          refine congrArg (fun t => ((D ≫ E).hom.app _).hom t) ?_
          refine (congrArg (fun t => (((pull e Λ).obj ((pull (p1) Λ).obj M)).obj.map
            (etPullCongr hs.symm ((etPull g).obj V)).op).hom
              ((((pull e Λ).obj ((pull (p1) Λ).obj M)).obj.map
                ((etPullCompIso e (p2)).hom.app ((etPull g).obj V)).op).hom t))
            (pbSec_restrict e _ _)).trans ?_
          refine (congrArg (fun t => (((pull e Λ).obj ((pull (p1) Λ).obj M)).obj.map
            (etPullCongr hs.symm ((etPull g).obj V)).op).hom t) (mapO_comp_apply _ _ _ _).symm).trans ?_
          refine (mapO_comp_apply _ _ _ _).symm.trans ?_
          exact map_congr_apply _ rfl _
    _ = (E.hom.app (op ((etPull b).obj ((etPull g).obj V)))).hom
        ((((pull (e ≫ p1) Λ).obj M).obj.map
          ((etPullCongr hs.symm ((etPull g).obj V) ≫
            (etPullCompIso e (p2)).hom.app ((etPull g).obj V) ≫
            (etPull e).map (bcSite p1 g f p2 w0 V)) ≫
            (etPullCompIso e (p1)).inv.app ((etPull f).obj V)).op).hom
          (pbSec (e ≫ p1) (V := (etPull f).obj V) x)) :=
          sh_comp_apply_of D E _ _ _ (hD _ x)
    _ = _ := hE _ x
    _ = _ := map_congr_apply _ (congrArg Quiver.Hom.op
          ((Category.assoc _ _ _).trans (ppsq_site p1 p2 w0 e hs hf w V))) _

end PpSqGen

section PpSq2

variable {Z P P' W : Scheme.{u}} {f : Z ⟶ P} [IsClosedImmersion f] {g : P' ⟶ P} {a : W ⟶ Z} {b : W ⟶ P'}

/-- `pullPushSq` unfolded. -/
theorem pullPushSq_eq (sq : IsPullback a b f g) (M : EtSh Λ Z) :
    pullPushSq sq M = closedBC f g M ≪≫
      (push (pullback.snd f g) Λ).mapIso (pushPullIso sq.isoPullback.hom _).symm ≪≫
      (pushCompIso Λ sq.isoPullback.hom (pullback.snd f g)).app _ ≪≫
      (pushCongr sq.isoPullback_hom_snd).app _ ≪≫
      (push b Λ).mapIso ((pullCompIso Λ sq.isoPullback.hom (pullback.fst f g)).symm.app M ≪≫
        (pullCongr Λ sq.isoPullback_hom_fst).app M) := by
  unfold pullPushSq; rfl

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

theorem conj_pullCongr_inv {A B : Scheme.{u}} {f f' : A ⟶ B} (h : f = f') :
    conjugateEquiv (pullAdj f Λ) (pullAdj f' Λ) (pullCongr Λ h).inv =
      (RamanujanPetersson.EtLeray.pushCongr (Λ := Λ) h).hom := by
  subst h
  simp only [pullCongr, RamanujanPetersson.EtLeray.pushCongr, eqToIso_refl, Iso.refl_inv, Iso.refl_hom]
  exact conjugateEquiv_id _

section PlSq

variable {U X V W Q : Scheme.{u}} (f : U ⟶ X) [Etale f] (g : V ⟶ X) (p : Q ⟶ U) (s : Q ⟶ V) [Etale s]
  (w0 : p ≫ f = s ≫ g) (e : W ⟶ Q) [Etale e] {a : W ⟶ U} {b : W ⟶ V} [Etale b]
  (hf : e ≫ p = a) (hs : e ≫ s = b)

variable (Λ) in
/-- The shape of `pullLshSq.inv` as a natural transformation. -/
def plsqN : pull a Λ ⋙ lsh b Λ ⟶ lsh f Λ ⋙ pull g Λ :=
  Functor.whiskerRight ((pullCongr Λ hf).inv ≫ (pullCompIso Λ e p).hom) (lsh b Λ) ≫
    Functor.whiskerLeft (pull p Λ ⋙ pull e Λ) (RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) hs).inv ≫
    Functor.whiskerLeft (pull p Λ ⋙ pull e Λ) (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) e s).hom ≫
    Functor.whiskerLeft (pull p Λ) (Functor.whiskerRight (lshPullAdj e Λ).counit (lsh s Λ)) ≫
    lshCell Λ f g p s w0

theorem plsqN_app (F : EtSh Λ U) :
    (plsqN Λ f g p s w0 e hf hs).app F =
      (lsh b Λ).map ((pullCongr Λ hf).inv.app F ≫ (pullCompIso Λ e p).hom.app F) ≫
      (RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) hs).inv.app ((pull e Λ).obj ((pull p Λ).obj F)) ≫
      (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) e s).hom.app ((pull e Λ).obj ((pull p Λ).obj F)) ≫
      (lsh s Λ).map ((lshPullAdj e Λ).counit.app ((pull p Λ).obj F)) ≫ (lshCell Λ f g p s w0).app F := by
  simp only [plsqN, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  obtain ⟨Cl, hCl⟩ : ∃ T, T = RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) hs := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ T, T = pullCongr Λ hf := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ T, T = lshCell Λ f g p s w0 := ⟨_, rfl⟩
  rw [← hCl, ← hCp, ← hL]
  rfl

end PlSq

section PlSq2

variable {U X V W : Scheme.{u}} {f : U ⟶ X} [Etale f] {g : V ⟶ X} {a : W ⟶ U} {b : W ⟶ V} [Etale b]

theorem lshPullIso_hom (e : W ⟶ pullback f g) [IsIso e] (Y : EtSh Λ (pullback f g)) :
    (lshPullIso e Y).hom = (lshPullAdj e Λ).counit.app Y := rfl

/-- `pullLshSq` unfolded. -/
theorem pullLshSq_eq (sq : IsPullback a b f g) (F : EtSh Λ U) :
    pullLshSq sq F = (lshPullBC Λ f g).app F ≪≫
      (lsh (pullback.snd f g) Λ).mapIso (lshPullIso sq.isoPullback.hom _).symm ≪≫
      (lshCompIso sq.isoPullback.hom (pullback.snd f g)).symm.app _ ≪≫
      (lshCongr sq.isoPullback_hom_snd).app _ ≪≫
      (lsh b Λ).mapIso ((pullCompIso Λ sq.isoPullback.hom (pullback.fst f g)).symm.app F ≪≫
        (pullCongr Λ sq.isoPullback_hom_fst).app F) := by
  unfold pullLshSq; rfl

end PlSq2

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PrSqU =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step C-c): statement-level unfoldings with variable pieces

Kernel-cheap forms of the definitions used in `pullRDerSq_hom_eq`. Each lemma states a definition's body with its
cast-carrying pieces (cells, units, `pushCompIso`, `pushCongr`) as VARIABLES `T` with `hT : T = ..`.
A proof that rewrites with these lemmas never exposes a definition body (whose instance proofs are auxiliary
`_proof_k` constants, unlike the inline proofs in statements), and the pieces stay free variables, so later
kernel checks never evaluate them.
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

/-- `bcMorSq` is `bcMorGen` of its cell, with the cell as a variable. -/
theorem bcMorSq_eqV {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) (q : ℕ) (G : EtSh Λ X) (T : push h Λ ⋙ pull ιY Λ ⟶ pull ιX Λ ⋙ push h' Λ)
    (hT : T = bcCell Λ ιX ιY h h' w) :
    bcMorSq Λ ιX ιY h h' w q G = bcMorGen (push h Λ) (push h' Λ) (pull ιX Λ) (pull ιY Λ) T q G := by
  subst hT
  rfl

/-- `(pushPullIso e Z).inv` is the unit, given as a variable. -/
theorem pushPullIso_invV {W' W'' : Scheme.{u}} (e : W'' ⟶ W') [IsIso e] (Z : EtSh Λ W')
    (T : 𝟭 (EtSh Λ W') ⟶ pull e Λ ⋙ push e Λ) (hT : T = (pullAdj e Λ).unit) :
    (pushPullIso e Z).inv = T.app Z := by
  subst hT
  rfl

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PrSqG =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step C-c generic): an iso-square tail of a base change morphism

For a square `β : R ⋙ Ld ⟶ Lc ⋙ R'` followed by a functor `Lc' : C' ⥤ C''` with a right functor `G`,
unit-like `η : 𝟭 ⟶ Lc' ⋙ G` and `κ : G ⋙ R' ≅ R''`, the composite square
`β'' = β ≫ R'(η Lc) ≫ κ (Lc' Lc)` has base change morphism
**`bcMorGen_isoTail`**: `bcMorGen β'' q X = bcMorGen β q X ≫ R'^q(η (Lc X)) ≫ rdpGen G κ q (Lc' (Lc X))`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] [EnoughInjectives C']
  {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  {C'' : Type u₅} [Category.{v₅} C''] [Abelian C''] [EnoughInjectives C'']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive] [PreservesFiniteLimits R']
  (R'' : C'' ⥤ D') [R''.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology] (β : R ⋙ Ld ⟶ Lc ⋙ R')
  (Lc' : C' ⥤ C'') [Lc'.Additive] [Lc'.PreservesHomology] [Lc'.PreservesMonomorphisms]
  [(Lc ⋙ Lc').PreservesHomology]
  (G : C'' ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G.PreservesInjectiveObjects]
  (η : 𝟭 C' ⟶ Lc' ⋙ G) (κ : G ⋙ R' ≅ R'')

/-- The comparison map `J ⟶ G (J')` lifting `η`. -/
def tailCx (Y : C') :
    (injectiveResolution Y).cocomplex ⟶ (injResMap G (injectiveResolution (Lc'.obj Y))).cocomplex :=
  (NatTrans.mapHomologicalComplex η _).app (injectiveResolution Y).cocomplex ≫
    (G.mapHomologicalComplex _).map (liftLc Lc' (injectiveResolution Y) (injectiveResolution (Lc'.obj Y)))

theorem tailCx_f (Y : C') (n : ℕ) : (tailCx Lc' G η Y).f n =
    η.app ((injectiveResolution Y).cocomplex.X n) ≫
      G.map ((liftLc Lc' (injectiveResolution Y) (injectiveResolution (Lc'.obj Y))).f n) := rfl

theorem tailCx_zero (Y : C') : (injectiveResolution Y).ι.f 0 ≫ (tailCx Lc' G η Y).f 0 =
    η.app Y ≫ (injResMap G (injectiveResolution (Lc'.obj Y))).ι.f 0 := by
  have h1 := η.naturality ((injectiveResolution Y).ι.f 0)
  simp only [Functor.id_map, Functor.comp_map] at h1
  rw [tailCx_f, injResMap_ι_f_zero, reassoc_of% h1, ← G.map_comp, liftLc_f_zero]
  rfl

/-- **Base change morphism of a square with an iso-type tail.** -/
theorem bcMorGen_isoTail (β'' : R ⋙ Ld ⟶ (Lc ⋙ Lc') ⋙ R'')
    (hβ : ∀ X, β''.app X = β.app X ≫ R'.map (η.app (Lc.obj X)) ≫ κ.hom.app (Lc'.obj (Lc.obj X)))
    (q : ℕ) (X : C) :
    bcMorGen R R'' (Lc ⋙ Lc') Ld β'' q X =
      bcMorGen R R' Lc Ld β q X ≫ (R'.rightDerived q).map (η.app (Lc.obj X)) ≫
        (rdpGen G κ q (Lc'.obj (Lc.obj X))).hom := by
  have hN := InjectiveResolution.isoRightDerivedObj_inv_naturality (η.app (Lc.obj X))
    (injectiveResolution (Lc.obj X)) (injResMap G (injectiveResolution (Lc'.obj (Lc.obj X))))
    (tailCx Lc' G η (Lc.obj X)) (tailCx_zero Lc' G η (Lc.obj X)) R' q
  have hom : Homotopy ((Lc'.mapHomologicalComplex _).map
      (liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))) ≫
        liftLc Lc' (injectiveResolution (Lc.obj X)) (injectiveResolution (Lc'.obj (Lc.obj X))))
      (liftLc (Lc ⋙ Lc') (injectiveResolution X) (injectiveResolution (Lc'.obj (Lc.obj X)))) :=
    descRHomotopy (E := (ExRes.ofInj (injectiveResolution X)).map (Lc ⋙ Lc')) _ _ (by
      change Lc'.map (Lc.map ((injectiveResolution X).ι.f 0)) ≫
          (Lc'.map ((liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))).f 0) ≫
            (liftLc Lc' (injectiveResolution (Lc.obj X)) (injectiveResolution (Lc'.obj (Lc.obj X)))).f 0) =
        (Lc ⋙ Lc').map ((injectiveResolution X).ι.f 0) ≫
          (liftLc (Lc ⋙ Lc') (injectiveResolution X) (injectiveResolution (Lc'.obj (Lc.obj X)))).f 0
      rw [liftLc_f_zero, ← Lc'.map_comp_assoc, liftLc_f_zero, liftLc_f_zero])
  have chain : ((betaCx R R' Lc Ld β (injectiveResolution X).cocomplex ≫
      (R'.mapHomologicalComplex _).map (liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X)))) ≫
      (R'.mapHomologicalComplex _).map (tailCx Lc' G η (Lc.obj X))) ≫
      (Functor.mapHomologicalComplexCompIso κ _).hom.app (injectiveResolution (Lc'.obj (Lc.obj X))).cocomplex =
      betaCx R R'' (Lc ⋙ Lc') Ld β'' (injectiveResolution X).cocomplex ≫
        (R''.mapHomologicalComplex _).map ((Lc'.mapHomologicalComplex _).map
          (liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))) ≫
            liftLc Lc' (injectiveResolution (Lc.obj X)) (injectiveResolution (Lc'.obj (Lc.obj X)))) := by
    ext n
    have h1 : (liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))).f n ≫
        η.app ((injectiveResolution (Lc.obj X)).cocomplex.X n) =
        η.app (Lc.obj ((injectiveResolution X).cocomplex.X n)) ≫
          G.map (Lc'.map ((liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))).f n)) :=
      η.naturality _
    have h2 : κ.hom.app (Lc'.obj (Lc.obj ((injectiveResolution X).cocomplex.X n))) ≫
        R''.map (Lc'.map ((liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))).f n) ≫
          (liftLc Lc' (injectiveResolution (Lc.obj X)) (injectiveResolution (Lc'.obj (Lc.obj X)))).f n) =
        R'.map (G.map (Lc'.map ((liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))).f n) ≫
          (liftLc Lc' (injectiveResolution (Lc.obj X)) (injectiveResolution (Lc'.obj (Lc.obj X)))).f n)) ≫
        κ.hom.app ((injectiveResolution (Lc'.obj (Lc.obj X))).cocomplex.X n) :=
      (κ.hom.naturality _).symm
    have h3 : (liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))).f n ≫
        η.app ((injectiveResolution (Lc.obj X)).cocomplex.X n) ≫
          G.map ((liftLc Lc' (injectiveResolution (Lc.obj X)) (injectiveResolution (Lc'.obj (Lc.obj X)))).f n) =
        η.app (Lc.obj ((injectiveResolution X).cocomplex.X n)) ≫
          G.map (Lc'.map ((liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))).f n) ≫
            (liftLc Lc' (injectiveResolution (Lc.obj X)) (injectiveResolution (Lc'.obj (Lc.obj X)))).f n) := by
      rw [reassoc_of% h1, G.map_comp]
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, betaCx_f, hβ, tailCx_f,
      Functor.mapHomologicalComplexCompIso_hom_app_f, Category.assoc]
    rw [h2]
    simp only [← R'.map_comp_assoc]
    rw [h3]
  have key : HomologicalComplex.homologyMap (betaCx R R'' (Lc ⋙ Lc') Ld β'' (injectiveResolution X).cocomplex ≫
      (R''.mapHomologicalComplex _).map
        (liftLc (Lc ⋙ Lc') (injectiveResolution X) (injectiveResolution (Lc'.obj (Lc.obj X))))) q =
      HomologicalComplex.homologyMap (betaCx R R' Lc Ld β (injectiveResolution X).cocomplex ≫
        (R'.mapHomologicalComplex _).map (liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X)))) q ≫
      HomologicalComplex.homologyMap ((R'.mapHomologicalComplex _).map (tailCx Lc' G η (Lc.obj X))) q ≫
      HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso κ _).hom.app
        (injectiveResolution (Lc'.obj (Lc.obj X))).cocomplex) q := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, ← Category.assoc, chain]
    exact (((R''.mapHomotopy hom).compLeft _).homologyMap_eq q).symm
  rw [bcMorGen_eq R R'' (Lc ⋙ Lc') Ld β'' q (injectiveResolution X) (injectiveResolution (Lc'.obj (Lc.obj X))),
    bcMorGen_eq R R' Lc Ld β q (injectiveResolution X) (injectiveResolution (Lc.obj X))]
  simp only [bcMorRes, Category.assoc]
  rw [reassoc_of% hN]
  simp only [rdpGen, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map, Iso.inv_hom_id_assoc, key, Category.assoc]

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

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- σ on `P0 ×_S Y` of the base-changed σ-data, typed on `pullback c0.fbar g`. -/
def bcSP (d0 : CptIso c0 c0) (eY : Y ≅ Y) (hg : g ≫ d0.eB.hom = eY.hom ≫ g) :
    pullback c0.fbar g ⟶ pullback c0.fbar g :=
  (cptIsoBC d0 eY hg).eP.hom

/-- σ on `Z0 ×_S Y` of the base-changed σ-data, typed on `pullback (c0.i ≫ c0.fbar) g`. -/
def bcSZ (d0 : CptIso c0 c0) (eY : Y ≅ Y) (hg : g ≫ d0.eB.hom = eY.hom ≫ g) :
    pullback (c0.i ≫ c0.fbar) g ⟶ pullback (c0.i ≫ c0.fbar) g :=
  (cptIsoBC d0 eY hg).eZ.hom

/-- σ on `Z0 ×_S Zd` of the product σ-data, typed on `pullback (c0.i ≫ c0.fbar) (d.i ≫ d.fbar)`. -/
def prSZ (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) :
    pullback (c0.i ≫ c0.fbar) (d.i ≫ d.fbar) ⟶ pullback (c0.i ≫ c0.fbar) (d.i ≫ d.fbar) :=
  (cptIsoProd d0 dd hB).eZ.hom

theorem bcSP_hi (d0 : CptIso c0 c0) (eY : Y ≅ Y) (hg : g ≫ d0.eB.hom = eY.hom ≫ g) :
    bcI c0 (g := g) ≫ bcSP c0 d0 eY hg = bcSZ c0 d0 eY hg ≫ bcI c0 (g := g) :=
  (cptIsoBC d0 eY hg).hi

theorem bcSP_hf (d0 : CptIso c0 c0) (eY : Y ≅ Y) (hg : g ≫ d0.eB.hom = eY.hom ≫ g) :
    pullback.snd c0.fbar g ≫ eY.hom = bcSP c0 d0 eY hg ≫ pullback.snd c0.fbar g :=
  (cptIsoBC d0 eY hg).hf

end Aligned

section FaceC

end FaceC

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

variable {U Z : Scheme.{u}} (j : U ⟶ Z) [Etale j]

/-- The counit of `j_! ⊣ j^*` through `pullIsoRes` and the counit of `j_! ⊣ res j`. -/
theorem lshPullAdj_counit_app (M : EtSh Λ Z) :
    (lshPullAdj j Λ).counit.app M =
      (lsh j Λ).map ((pullIsoRes j Λ).hom.app M) ≫ (lshAdj j Λ).counit.app M := by
  rw [← Adjunction.homEquiv_symm_id, lshPullAdj, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    Adjunction.homEquiv_counit, Category.id_comp]
  rfl

end Counit

section Mate

variable {U Z U' Z' : Scheme.{u}} (j : U ⟶ Z) [Etale j] (b : Z' ⟶ Z) (a : U' ⟶ U) (j' : U' ⟶ Z') [Etale j']
  (w : a ≫ j = j' ≫ b)

/-- **The mate of `lshCell` is the pull-pull square `Mate.sqQ`.** -/
theorem mate_lshCell :
    mateEquiv (lshPullAdj j Λ) (lshPullAdj j' Λ) (lshCell Λ j b a j' w) = (Mate.sqQ j' j b a w).hom := by
  apply (mateEquiv (pullAdj b Λ) (pullAdj a Λ)).injective
  exact (iterated_mateEquiv_conjugateEquiv (lshPullAdj j Λ) (lshPullAdj j' Λ) (pullAdj a Λ) (pullAdj b Λ)
    (lshCell Λ j b a j' w)).trans (conj_lshCell j b a j' w)

/-- **`lshCell` against the counits.** -/
theorem lshCell_counit (M : EtSh Λ Z) :
    (lshCell Λ j b a j' w).app ((pull j Λ).obj M) ≫ (pull b Λ).map ((lshPullAdj j Λ).counit.app M) =
      (lsh j' Λ).map ((Mate.sqQ j' j b a w).hom.app M) ≫ (lshPullAdj j' Λ).counit.app ((pull b Λ).obj M) := by
  rw [← mate_lshCell j b a j' w]
  exact (mateEquiv_counit (lshPullAdj j Λ) (lshPullAdj j' Λ) (lshCell Λ j b a j' w) M).symm

end Mate

section TrJ

end TrJ

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsDat =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: the concrete σ-data of `keySigma`

For σ-data `d0 : CptIso c0 c0`, `dd : CptIso d d` over a common `σ_S` (`hB`) and `hg : g ≫ σ_S = σ_Y ≫ g`:
* `sigA`: σ on `P0 ×_S Zd` (`pullback.map` of `d0.eP`, `dd.eZ`), typed on `pullback c0.fbar (d.i ≫ d.fbar)`;
* `sigP`: σ on `P0 ×_S Pd` (`(cptIsoProd d0 dd hB).eP.hom`), typed on `pullback c0.fbar d.fbar`;
* the seven squares `sig_wg`, `sig_wP`, `sig_wc`, `sig_wq`, `sig_wpi`, `sig_wι`, `sig_wg'` that `keySigma` takes.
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

section KsDat

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB)

/-- σ on `P0 ×_S Zd`. -/
def sigA : pullback c0.fbar (d.i ≫ d.fbar) ⟶ pullback c0.fbar (d.i ≫ d.fbar) :=
  pullback.map c0.fbar (d.i ≫ d.fbar) c0.fbar (d.i ≫ d.fbar) d0.eP.hom dd.eZ.hom dd.eB.hom
    (by rw [← hB]; exact d0.hf) (cptIso_hZ dd)

/-- σ on `P0 ×_S Pd` (the product σ-data), typed on `pullback c0.fbar d.fbar`. -/
def sigP : pullback c0.fbar d.fbar ⟶ pullback c0.fbar d.fbar :=
  (cptIsoProd d0 dd hB).eP.hom

@[reassoc (attr := simp)]
theorem sigA_fst : sigA c0 d d0 dd hB ≫ pullback.fst c0.fbar (d.i ≫ d.fbar) =
    pullback.fst c0.fbar (d.i ≫ d.fbar) ≫ d0.eP.hom := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sigA_snd : sigA c0 d d0 dd hB ≫ pullback.snd c0.fbar (d.i ≫ d.fbar) =
    pullback.snd c0.fbar (d.i ≫ d.fbar) ≫ dd.eZ.hom := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem sigP_fst : sigP c0 d d0 dd hB ≫ pullback.fst c0.fbar d.fbar =
    pullback.fst c0.fbar d.fbar ≫ d0.eP.hom := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sigP_snd : sigP c0 d d0 dd hB ≫ pullback.snd c0.fbar d.fbar =
    pullback.snd c0.fbar d.fbar ≫ dd.eP.hom := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem prSZ_fst : prSZ c0 d d0 dd hB ≫ pullback.fst (c0.i ≫ c0.fbar) (d.i ≫ d.fbar) =
    pullback.fst (c0.i ≫ c0.fbar) (d.i ≫ d.fbar) ≫ d0.eZ.hom := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem prSZ_snd : prSZ c0 d d0 dd hB ≫ pullback.snd (c0.i ≫ c0.fbar) (d.i ≫ d.fbar) =
    pullback.snd (c0.i ≫ c0.fbar) (d.i ≫ d.fbar) ≫ dd.eZ.hom := pullback.lift_snd _ _ _

theorem sig_wg : pullback.snd c0.fbar (d.i ≫ d.fbar) ≫ dd.eZ.hom =
    sigA c0 d d0 dd hB ≫ pullback.snd c0.fbar (d.i ≫ d.fbar) := (sigA_snd c0 d d0 dd hB).symm

theorem sig_wg' : pullback.snd c0.fbar d.fbar ≫ dd.eP.hom =
    sigP c0 d d0 dd hB ≫ pullback.snd c0.fbar d.fbar := (sigP_snd c0 d d0 dd hB).symm

theorem sig_wP : iP c0 d ≫ sigA c0 d d0 dd hB = prSZ c0 d d0 dd hB ≫ iP c0 d := by
  apply pullback.hom_ext
  · simp only [Category.assoc, sigA_fst, iP_fst_assoc, iP_fst, prSZ_fst_assoc, d0.hi]
  · simp only [Category.assoc, sigA_snd, iP_snd_assoc, iP_snd, prSZ_snd]

theorem sig_wpi : prodI c0 d ≫ sigP c0 d d0 dd hB = prSZ c0 d d0 dd hB ≫ prodI c0 d := by
  apply pullback.hom_ext
  · simp only [Category.assoc, sigP_fst, prodI_fst_assoc, prodI_fst, prSZ_fst_assoc, d0.hi]
  · simp only [Category.assoc, sigP_snd, prodI_snd_assoc, prodI_snd, prSZ_snd_assoc, dd.hi]

theorem sig_wι : iD c0 d ≫ sigP c0 d d0 dd hB = sigA c0 d d0 dd hB ≫ iD c0 d := by
  apply pullback.hom_ext
  · simp only [Category.assoc, sigP_fst, iD_fst_assoc, iD_fst, sigA_fst]
  · simp only [Category.assoc, sigP_snd, iD_snd_assoc, iD_snd, sigA_snd_assoc, dd.hi]

variable (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)

@[reassoc (attr := simp)]
theorem bcSP_fst : bcSP c0 d0 dd.eX hg ≫ pullback.fst c0.fbar g = pullback.fst c0.fbar g ≫ d0.eP.hom :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem bcSP_snd : bcSP c0 d0 dd.eX hg ≫ pullback.snd c0.fbar g = pullback.snd c0.fbar g ≫ dd.eX.hom :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem bcSZ_fst : bcSZ c0 d0 dd.eX hg ≫ pullback.fst (c0.i ≫ c0.fbar) g =
    pullback.fst (c0.i ≫ c0.fbar) g ≫ d0.eZ.hom := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem bcSZ_snd : bcSZ c0 d0 dd.eX hg ≫ pullback.snd (c0.i ≫ c0.fbar) g =
    pullback.snd (c0.i ≫ c0.fbar) g ≫ dd.eX.hom := pullback.lift_snd _ _ _

theorem sig_wc : bcSP c0 d0 dd.eX hg ≫ mapJ d c0.fbar = mapJ d c0.fbar ≫ sigA c0 d d0 dd hB := by
  apply pullback.hom_ext
  · simp only [Category.assoc, sigA_fst, mapJ_fst_assoc, mapJ_fst, bcSP_fst]
  · simp only [Category.assoc, sigA_snd, mapJ_snd_assoc, mapJ_snd, bcSP_snd_assoc, dd.hj]

theorem sig_wq : bcSZ c0 d0 dd.eX hg ≫ mapJ d (c0.i ≫ c0.fbar) =
    mapJ d (c0.i ≫ c0.fbar) ≫ prSZ c0 d d0 dd hB := by
  apply pullback.hom_ext
  · simp only [Category.assoc, prSZ_fst, mapJ_fst_assoc, mapJ_fst, bcSZ_fst]
  · simp only [Category.assoc, prSZ_snd, mapJ_snd_assoc, mapJ_snd, bcSZ_snd_assoc, dd.hj]

end KsDat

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

theorem transport_row0_key (N : C) (m : ℕ) (x : Ext A ((R.rightDerived 1).obj N) m) :
    ((x.mapExactFunctor eD).comp (Ext.mk₀ (trIso eC eD αR 1 N).hom) (add_zero m)).comp
        (Ext.mk₀ (r1Iso (injectiveResolution (eC.obj N)) R').hom) (add_zero m) =
      (((x.comp (Ext.mk₀ (r1Iso (injectiveResolution N) R).hom) (add_zero m)).mapExactFunctor eD).comp
        (Ext.mk₀ ((PreservesCokernel.iso eD (Rπ (injectiveResolution N) R)).hom ≫
          (c1 eC eD αR (injectiveResolution N)).hom)) (add_zero m)).comp
        (Ext.mk₀ (cMap (ePres eC (injectiveResolution N)) (injectiveResolution (eC.obj N)) (𝟙 _)
          (eDesc eC (injectiveResolution N)) (InjectiveResolution.desc_commutes_zero _ _ _) R'))
        (add_zero m) := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀]
  rw [trIso_one_r1Iso]
  simp only [Category.assoc]

theorem transport_delta (N : C) (k : ℕ) (z : Ext (L.obj A) (Qc (injectiveResolution N)) (k + 1)) :
    deltaQ (L'.obj (eD.obj A)) (injectiveResolution (eC.obj N)) (k + 1) (k + 1 + 1) rfl
        ((tC eC eD αL A (Qc (injectiveResolution N)) (k + 1) z).comp
          (Ext.mk₀ (eQcMap eC (injectiveResolution N))) (add_zero _)) =
      tC eC eD αL A N (k + 1 + 1) (deltaQ (L.obj A) (injectiveResolution N) (k + 1) (k + 1 + 1) rfl z) := by
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
  exact (deltaQ_nat (ePres eC (injectiveResolution N)) (injectiveResolution (eC.obj N)) (𝟙 _)
    (eDesc eC (injectiveResolution N)) (InjectiveResolution.desc_commutes_zero _ _ _) _ (k + 1) (k + 1 + 1)
      rfl _).trans ((Ext.comp_mk₀_id _).trans ((deltaQ_ePres eC (injectiveResolution N) _ (k + 1)
        (k + 1 + 1) rfl _).trans ((tC_comp_extClass eC eD αL A (presQ_shortExact (injectiveResolution N))
          (k + 1) z).symm.trans (congrArg (tC eC eD αL A N (k + 1 + 1)) (deltaQ_apply _ _ _ _ _ z).symm))))

end RamanujanPetersson.EtLeray

end

end


