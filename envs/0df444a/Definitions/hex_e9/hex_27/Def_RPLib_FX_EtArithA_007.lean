-- Prove2me | Definitions.hex_e9.hex_27.Def_RPLib_FX_EtArithA_007
-- name    : RPLib_FX_EtArithA_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:14:18.201684+00:00
-- url     : https://prove2.me/theorems/e927e4b8-8929-559c-a439-1ebe69b866bf
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 007
-- statement:
--   File 007 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_KsClA`: S4-EtArith-A, part KEY-SIGMA (closed A): the derived closed core of `closedKeyIso` and its σ-square
--   * `S4.Def_RP_EtArith_A_KsClB`: S4-EtArith-A, part KEY-SIGMA (closed B): the σ-square of `closedKeyIso` (generic in the schemes)
--   * `S4.Def_RP_EtArith_A_KsBrC`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step C): `closedKeyIso` is `closedGen`
--   * `S4.Def_RP_EtArith_A_PrSqU`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): statement-level unfoldings with variable pieces
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_e2.hex_06.Def_RPLib_FX_EtArithA_003

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 007

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_KsClA`: S4-EtArith-A, part KEY-SIGMA (closed A): the derived closed core of `closedKeyIso` and its σ-square
* `S4.Def_RP_EtArith_A_KsClB`: S4-EtArith-A, part KEY-SIGMA (closed B): the σ-square of `closedKeyIso` (generic in the schemes)
* `S4.Def_RP_EtArith_A_KsBrC`: S4-EtArith-A, part KEY-SIGMA (closed bridge, step C): `closedKeyIso` is `closedGen`
* `S4.Def_RP_EtArith_A_PrSqU`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): statement-level unfoldings with variable pieces
-/

set_option autoImplicit false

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

/-- The cube of cells behind `core2_sigma` (two horizontal pastings). -/
theorem core2_cell (X : EtSh Λ A) :
    (bcCell Λ sZ sP i i₁ wi).app ((push g Λ).obj X) ≫ (push i₁ Λ).map ((bcCell Λ sA sZ g g₁ wg).app X) ≫
        ((pushCompIso Λ g₁ i₁).hom ≫ (pushCompIso Λ ι₁ g₁' ≪≫ eqToIso (by rw [w₁])).inv).app
          ((pull sA Λ).obj X) =
      (pull sP Λ).map (((pushCompIso Λ g i).hom ≫ (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [w])).inv).app X) ≫
        (bcCell Λ sA' sP g' g₁' wg').app ((push ι Λ).obj X) ≫
        (push g₁' Λ).map ((bcCell Λ sA sA' ι ι₁ wι).app X) := by
  have wk : (g₁ ≫ i₁) ≫ sP = sA ≫ (g ≫ i) := by
    rw [Category.assoc, wi, ← Category.assoc, wg, Category.assoc]
  have P1 := bcCell_pasteH (Λ := Λ) sA sZ sP g i g₁ i₁ wg wi (g ≫ i) (g₁ ≫ i₁) rfl rfl wk X
  have P2 := bcCell_pasteH (Λ := Λ) sA sA' sP ι g' ι₁ g₁' wι wg' (g ≫ i) (g₁ ≫ i₁) w.symm w₁.symm wk X
  have e1 : (pushCompIso Λ g i).hom = (pushCompIso' Λ g i (g ≫ i) rfl).hom := by
    simp [pushCompIso', RamanujanPetersson.EtLeray.pushCongr]
  have e1₁ : (pushCompIso Λ g₁ i₁).hom = (pushCompIso' Λ g₁ i₁ (g₁ ≫ i₁) rfl).hom := by
    simp [pushCompIso', RamanujanPetersson.EtLeray.pushCongr]
  have e2 : (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [w])) = pushCompIso' Λ ι g' (g ≫ i) w.symm := rfl
  have e2₁ : (pushCompIso Λ ι₁ g₁' ≪≫ eqToIso (by rw [w₁])) = pushCompIso' Λ ι₁ g₁' (g₁ ≫ i₁) w₁.symm := rfl
  rw [e2, e2₁, NatTrans.comp_app, NatTrans.comp_app, e1, e1₁]
  have P1' := P1 =≫ (pushCompIso' Λ ι₁ g₁' (g₁ ≫ i₁) w₁.symm).inv.app ((pull sA Λ).obj X)
  have P2' := P2 =≫ (pushCompIso' Λ ι₁ g₁' (g₁ ≫ i₁) w₁.symm).inv.app ((pull sA Λ).obj X)
  simp only [Category.assoc, Iso.hom_inv_id_app] at P1' P2'
  erw [Category.comp_id] at P2'
  rw [P1', P2']
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc (pull sP Λ) ((pushCompIso' Λ ι g' (g ≫ i) w.symm).inv.app X),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The σ-square of the derived closed core of `closedKeyIso`** (generic in the schemes). -/
theorem core2_sigma (q : ℕ) (Y : EtSh Λ A) :
    (bcCell Λ sZ sP i i₁ wi).app (((push g Λ).rightDerived q).obj Y) ≫
        (push i₁ Λ).map (bcMorSq Λ sA sZ g g₁ wg q Y) ≫ (core2 ι₁ g₁' g₁ i₁ w₁ q ((pull sA Λ).obj Y)).inv =
      (pull sP Λ).map (core2 ι g' g i w q Y).inv ≫ bcMorSq Λ sA' sP g' g₁' wg' q ((push ι Λ).obj Y) ≫
        ((push g₁' Λ).rightDerived q).map ((bcCell Λ sA sA' ι ι₁ wι).app Y) :=
  sq_transport (core2_inv_eq ι₁ g₁' g₁ i₁ w₁ q ((pull sA Λ).obj Y)) (core2_inv_eq ι g' g i w q Y)
    (bcCube (Sc := pull sA Λ) (Sd := pull sZ Λ) (Sc' := pull sA' Λ) (Sd' := pull sP Λ) _ _
      (bcCell Λ sA sZ g g₁ wg) (bcCell Λ sA' sP g' g₁' wg') (bcCell Λ sA sA' ι ι₁ wι) (bcCell Λ sZ sP i i₁ wi)
      (core2_cell ι g' g i w ι₁ g₁' g₁ i₁ w₁ sA sA' sZ sP wι wg' wg wi) q Y)

/-- `core2_sigma` with the cores as `.hom`. -/
theorem core2_sigma_hom (q : ℕ) (Y : EtSh Λ A) :
    (pull sP Λ).map (core2 ι g' g i w q Y).hom ≫ (bcCell Λ sZ sP i i₁ wi).app (((push g Λ).rightDerived q).obj Y) ≫
        (push i₁ Λ).map (bcMorSq Λ sA sZ g g₁ wg q Y) =
      bcMorSq Λ sA' sP g' g₁' wg' q ((push ι Λ).obj Y) ≫
        ((push g₁' Λ).rightDerived q).map ((bcCell Λ sA sA' ι ι₁ wι).app Y) ≫
        (core2 ι₁ g₁' g₁ i₁ w₁ q ((pull sA Λ).obj Y)).hom := by
  have h := core2_sigma ι g' g i w ι₁ g₁' g₁ i₁ w₁ sA sA' sZ sP wι wg' wg wi q Y
  simp only [← Category.assoc]
  rw [← Iso.comp_inv_eq]
  simp only [Category.assoc]
  rw [h, ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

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

end Gen

section Sigma

variable {Nn A A' Z P Nn₁ A₁ A₁' Z₁ P₁ : Scheme.{u}}
  (iP : Nn ⟶ A) (ι : A ⟶ A') [IsClosedImmersion ι] (pi : Nn ⟶ A') (hc : iP ≫ ι = pi)
  (g' : A' ⟶ P) (g : A ⟶ Z) (i : Z ⟶ P) [IsClosedImmersion i] (w : ι ≫ g' = g ≫ i)
  (iP₁ : Nn₁ ⟶ A₁) (ι₁ : A₁ ⟶ A₁') [IsClosedImmersion ι₁] (pi₁ : Nn₁ ⟶ A₁') (hc₁ : iP₁ ≫ ι₁ = pi₁)
  (g₁' : A₁' ⟶ P₁) (g₁ : A₁ ⟶ Z₁) (i₁ : Z₁ ⟶ P₁) [IsClosedImmersion i₁] (w₁ : ι₁ ≫ g₁' = g₁ ≫ i₁)
  (sN : Nn₁ ⟶ Nn) (sA : A₁ ⟶ A) (sA' : A₁' ⟶ A') (sZ : Z₁ ⟶ Z) (sP : P₁ ⟶ P)
  (wP : iP₁ ≫ sA = sN ≫ iP) (wpi : pi₁ ≫ sA' = sN ≫ pi)
  (wι : ι₁ ≫ sA' = sA ≫ ι) (wg' : g₁' ≫ sP = sA' ≫ g') (wg : g₁ ≫ sZ = sA ≫ g) (wi : i₁ ≫ sP = sZ ≫ i)

include wι in
/-- **The σ-square of `closedKeyIso`** (generic in the schemes). -/
theorem closedGen_sigma (q : ℕ) (N0 : EtSh Λ Nn) :
    (pull sP Λ).map (closedGen iP ι pi hc g' g i w q N0).hom ≫
        (bcCell Λ sZ sP i i₁ wi).app (((push g Λ).rightDerived q).obj ((push iP Λ).obj N0)) ≫
        (push i₁ Λ).map (bcMorSq Λ sA sZ g g₁ wg q ((push iP Λ).obj N0) ≫
          ((push g₁ Λ).rightDerived q).map (X := (pull sA Λ).obj ((push iP Λ).obj N0))
            (Y := (push iP₁ Λ).obj ((pull sN Λ).obj N0)) ((bcCell Λ sN sA iP iP₁ wP).app N0)) =
      bcMorSq Λ sA' sP g' g₁' wg' q ((push pi Λ).obj N0) ≫
        ((push g₁' Λ).rightDerived q).map (X := (pull sA' Λ).obj ((push pi Λ).obj N0))
          (Y := (push pi₁ Λ).obj ((pull sN Λ).obj N0)) ((bcCell Λ sN sA' pi pi₁ wpi).app N0) ≫
        (closedGen iP₁ ι₁ pi₁ hc₁ g₁' g₁ i₁ w₁ q ((pull sN Λ).obj N0)).hom :=
  sigma_paste (pull sP Λ) (push i₁ Λ) ((push g₁' Λ).rightDerived q)
    (closedGen_hom iP ι pi hc g' g i w q N0) (closedGen_hom iP₁ ι₁ pi₁ hc₁ g₁' g₁ i₁ w₁ q ((pull sN Λ).obj N0))
    (core2_sigma_hom ι g' g i w ι₁ g₁' g₁ i₁ w₁ sA sA' sZ sP wι wg' wg wi q ((push iP Λ).obj N0))
    (core2_natural ι₁ g₁' g₁ i₁ w₁ q (Y := (pull sA Λ).obj ((push iP Λ).obj N0))
      (Y' := (push iP₁ Λ).obj ((pull sN Λ).obj N0)) ((bcCell Λ sN sA iP iP₁ wP).app N0))
    (bcMorSq_natural Λ sA' sP g' g₁' wg' q _)
    (cell_flip (pull sA' Λ) (bcCell_pasteH (Λ := Λ) sN sA sA' iP ι iP₁ ι₁ wP wι pi pi₁ hc.symm hc₁.symm wpi N0)
      (phiC_pc' iP ι pi hc N0) (pc'_phiC iP₁ ι₁ pi₁ hc₁ ((pull sN Λ).obj N0)))

end Sigma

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

end ShapeEq

universe u

variable {Λ : Type u} [CommRing Λ]
variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **`closedKeyIso` is `closedGen`** at the data of `c0, d`. -/
theorem closedKeyIso_eq (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    closedKeyIso c0 d q F = closedGen (iP c0 d) (iD c0 d) (prodI c0 d) (iP_comp c0 d)
      (pullback.snd c0.fbar d.fbar) (prZ c0 d) d.i (iD_snd c0 d) q ((lsh (prodJ c0 d) Λ).obj F) :=
  (closedKeyIso_eqT c0 d q F).trans (keyShape_eq (push (iD c0 d) Λ) (push d.i Λ) _ (pushCompIso Λ (prZ c0 d) d.i)
    q (midSh c0 d F) _ _ (rdp_eq (iD c0 d) _ _ (iD_snd c0 d) q _))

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

/-- `rdp_eq` with the two pieces of the comparison iso, `pushCompIso` and `pushCongr`, as variables. -/
theorem rdp_eqV {P P' B : Scheme.{u}} (ι : P ⟶ P') [IsClosedImmersion ι] (g' : P' ⟶ B) (g : P ⟶ B)
    (h : ι ≫ g' = g) (n : ℕ) (Y : EtSh Λ P) (TP : push ι Λ ⋙ push g' Λ ≅ push (ι ≫ g') Λ)
    (hTP : TP = pushCompIso Λ ι g') (TC : push (ι ≫ g') Λ ≅ push g Λ)
    (hTC : TC = EtLeray.pushCongr (Λ := Λ) h) :
    rightDerivedPushIso ι g' g h n Y = rdpGen (push ι Λ) (TP ≪≫ TC) n Y := by
  subst hTP hTC
  exact rdp_eq ι g' g h n Y

end RamanujanPetersson.EtArithA

end

end


