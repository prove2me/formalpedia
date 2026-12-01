-- Prove2me | Definitions.hex_95.hex_89.Def_RPLib_FX_EtArithA_004
-- name    : RPLib_FX_EtArithA_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:13:08.392726+00:00
-- url     : https://prove2.me/theorems/9589131f-3dfb-5ed4-9f39-4d3b5a7f8cda
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 004
-- statement:
--   File 004 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_TrJ`: The lsh half of `extTr` is the extension-by-zero base change cell
--   * `S4.Def_RP_EtArith_A_PrSqA`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c, first half): `resRDerIso` is a base change morphism
--   * `S4.Def_RP_EtArith_A_PrSqV`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): the body of `pullRDerSq`
--   * `S4.Def_RP_EtArith_A_OkV`: S4-EtArith-A, part KEY-SIGMA (face C): the body of `openKeyIso`
--   * `S4.Def_RP_EtArith_A_KsSigA`: S4-EtArith-A, part KEY-SIGMA: helpers for the σ-square of `keyIso`
--   * `S4.Def_RP_EtArith_A_KnOpA`: S4-EtArith-A, part P5d (2a/3): the data `knOpTh`, `knOpO` of `openNat_gen'` for `openKeyIso`
--   * `S4.Def_RP_EtArith_A_TrBcB`: S4-EtArith-A, part P5a(ii): dimension shift on cocycle classes
--   * `S4.Def_RP_EtArith_A_LerA`: S4-EtArith-A, part P5b(i): the one-row Leray isomorphism is natural in the source `A`
--   * `S4.Def_RP_EtLeray_TrC`: S4-EtLeray, part 25: row `1` under transport
--   * `S4.Def_RP_EtLeray_TrD`: S4-EtLeray, part 26: `rowEquiv` and `lerayRowEquiv` under transport
--   * `S4.Def_RP_EtArith_A_TrBcC`: S4-EtArith-A, part P5a(iii): `trIso = bcMorGen`
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_62.hex_42.Def_RPLib_FX_EtPBCC3_022
import Definitions.hex_3e.hex_a5.Def_RPLib_FX_EtArithA_001
import Definitions.hex_7a.hex_d1.Def_RPLib_FX_EtArithA_002

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 004

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_TrJ`: The lsh half of `extTr` is the extension-by-zero base change cell
* `S4.Def_RP_EtArith_A_PrSqA`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c, first half): `resRDerIso` is a base change morphism
* `S4.Def_RP_EtArith_A_PrSqV`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): the body of `pullRDerSq`
* `S4.Def_RP_EtArith_A_OkV`: S4-EtArith-A, part KEY-SIGMA (face C): the body of `openKeyIso`
* `S4.Def_RP_EtArith_A_KsSigA`: S4-EtArith-A, part KEY-SIGMA: helpers for the σ-square of `keyIso`
* `S4.Def_RP_EtArith_A_KnOpA`: S4-EtArith-A, part P5d (2a/3): the data `knOpTh`, `knOpO` of `openNat_gen'` for `openKeyIso`
* `S4.Def_RP_EtArith_A_TrBcB`: S4-EtArith-A, part P5a(ii): dimension shift on cocycle classes
* `S4.Def_RP_EtArith_A_LerA`: S4-EtArith-A, part P5b(i): the one-row Leray isomorphism is natural in the source `A`
* `S4.Def_RP_EtLeray_TrC`: S4-EtLeray, part 25: row `1` under transport
* `S4.Def_RP_EtLeray_TrD`: S4-EtLeray, part 26: `rowEquiv` and `lerayRowEquiv` under transport
* `S4.Def_RP_EtArith_A_TrBcC`: S4-EtArith-A, part P5a(iii): `trIso = bcMorGen`
-/

set_option autoImplicit false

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

end Gen

section TrJ

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- **`conj (trJ.inv)` is a chain of `pull`/`push` isomorphisms.** -/
theorem conj_trJ_inv :
    conjugateEquiv ((lshPullAdj c₁.j Λ).comp (pullAdj d.eZ.hom Λ)) ((pullAdj d.eX.hom Λ).comp (lshPullAdj c₂.j Λ))
      (trJ Λ d).inv =
    Functor.whiskerRight (pullIsoPushInv Λ d.eZ.symm).inv (pull c₁.j Λ) ≫ (pullCompIso Λ c₁.j d.eZ.inv).inv ≫
      (pullCongr Λ d.hj').hom ≫ (pullCompIso Λ d.eX.inv c₂.j).hom ≫
      Functor.whiskerLeft (pull c₂.j Λ) (pullIsoPushInv Λ d.eX.symm).hom := by
  have p1 : conjugateEquiv ((lshPullAdj c₁.j Λ).comp (pullAdj d.eZ.hom Λ))
      ((lshPullAdj c₁.j Λ).comp (C1.pushEquiv Λ d.eZ.symm).toAdjunction)
      (Functor.whiskerLeft (lsh c₁.j Λ) (pullIsoPushInv Λ d.eZ).inv) = 𝟙 _ :=
    (conjugateEquiv_whiskerLeft (pullAdj d.eZ.hom Λ) (C1.pushEquiv Λ d.eZ.symm).toAdjunction
      (lshPullAdj c₁.j Λ) (pullIsoPushInv Λ d.eZ).inv).trans
      (by rw [conj_pullIsoPushInv_inv, Functor.whiskerRight_id'])
  have p2 : conjugateEquiv ((lshPullAdj c₁.j Λ).comp (C1.pushEquiv Λ d.eZ.symm).toAdjunction)
      ((lshPullAdj c₁.j Λ).comp (lshPullAdj d.eZ.inv Λ))
      (Functor.whiskerLeft (lsh c₁.j Λ) (lshIsoPush Λ d.eZ.symm).hom) =
      Functor.whiskerRight (pullIsoPushInv Λ d.eZ.symm).inv (pull c₁.j Λ) :=
    (conjugateEquiv_whiskerLeft (C1.pushEquiv Λ d.eZ.symm).toAdjunction (lshPullAdj d.eZ.symm.hom Λ)
      (lshPullAdj c₁.j Λ) (lshIsoPush Λ d.eZ.symm).hom).trans
      (congrArg (fun t => Functor.whiskerRight t (pull c₁.j Λ)) (conj_lshIsoPush d.eZ.symm))
  have p3 := conj_lshCompIso (Λ := Λ) c₁.j d.eZ.inv
  have p4 := conj_lshCongr_inv (Λ := Λ) d.hj'
  have p5 := conj_lshCompIso_inv (Λ := Λ) d.eX.inv c₂.j
  have p6 : conjugateEquiv ((lshPullAdj d.eX.inv Λ).comp (lshPullAdj c₂.j Λ))
      ((C1.pushEquiv Λ d.eX.symm).toAdjunction.comp (lshPullAdj c₂.j Λ))
      (Functor.whiskerRight (lshIsoPush Λ d.eX.symm).inv (lsh c₂.j Λ)) =
      Functor.whiskerLeft (pull c₂.j Λ) (pullIsoPushInv Λ d.eX.symm).hom :=
    (conjugateEquiv_whiskerRight (lshPullAdj d.eX.symm.hom Λ) (C1.pushEquiv Λ d.eX.symm).toAdjunction
      (lshPullAdj c₂.j Λ) (lshIsoPush Λ d.eX.symm).inv).trans
      (congrArg (fun t => Functor.whiskerLeft (pull c₂.j Λ) t) (conj_lshIsoPush_inv d.eX.symm))
  have p7 : conjugateEquiv ((C1.pushEquiv Λ d.eX.symm).toAdjunction.comp (lshPullAdj c₂.j Λ))
      ((pullAdj d.eX.hom Λ).comp (lshPullAdj c₂.j Λ))
      (Functor.whiskerRight (pullIsoPushInv Λ d.eX).hom (lsh c₂.j Λ)) = 𝟙 _ :=
    (conjugateEquiv_whiskerRight (C1.pushEquiv Λ d.eX.symm).toAdjunction (pullAdj d.eX.hom Λ)
      (lshPullAdj c₂.j Λ) (pullIsoPushInv Λ d.eX).hom).trans
      (by rw [conj_pullIsoPushInv, Functor.whiskerLeft_id'])
  have hs : conjugateEquiv ((lshPullAdj c₁.j Λ).comp (pullAdj d.eZ.hom Λ))
      ((pullAdj d.eX.hom Λ).comp (lshPullAdj c₂.j Λ)) (trJ Λ d).inv =
      conjugateEquiv ((lshPullAdj c₁.j Λ).comp (pullAdj d.eZ.hom Λ))
        ((lshPullAdj c₁.j Λ).comp (C1.pushEquiv Λ d.eZ.symm).toAdjunction)
        (Functor.whiskerLeft (lsh c₁.j Λ) (pullIsoPushInv Λ d.eZ).inv) ≫
      conjugateEquiv ((lshPullAdj c₁.j Λ).comp (C1.pushEquiv Λ d.eZ.symm).toAdjunction)
        ((lshPullAdj c₁.j Λ).comp (lshPullAdj d.eZ.inv Λ))
        (Functor.whiskerLeft (lsh c₁.j Λ) (lshIsoPush Λ d.eZ.symm).hom) ≫
      conjugateEquiv ((lshPullAdj c₁.j Λ).comp (lshPullAdj d.eZ.inv Λ)) (lshPullAdj (c₁.j ≫ d.eZ.inv) Λ)
        (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) c₁.j d.eZ.inv).hom ≫
      conjugateEquiv (lshPullAdj (c₁.j ≫ d.eZ.inv) Λ) (lshPullAdj (d.eX.inv ≫ c₂.j) Λ)
        (RamanujanPetersson.EtLeray.lshCongr (Λ := Λ) d.hj').inv ≫
      conjugateEquiv (lshPullAdj (d.eX.inv ≫ c₂.j) Λ) ((lshPullAdj d.eX.inv Λ).comp (lshPullAdj c₂.j Λ))
        (RamanujanPetersson.EtLeray.lshCompIso (Λ := Λ) d.eX.inv c₂.j).inv ≫
      conjugateEquiv ((lshPullAdj d.eX.inv Λ).comp (lshPullAdj c₂.j Λ))
        ((C1.pushEquiv Λ d.eX.symm).toAdjunction.comp (lshPullAdj c₂.j Λ))
        (Functor.whiskerRight (lshIsoPush Λ d.eX.symm).inv (lsh c₂.j Λ)) ≫
      conjugateEquiv ((C1.pushEquiv Λ d.eX.symm).toAdjunction.comp (lshPullAdj c₂.j Λ))
        ((pullAdj d.eX.hom Λ).comp (lshPullAdj c₂.j Λ))
        (Functor.whiskerRight (pullIsoPushInv Λ d.eX).hom (lsh c₂.j Λ)) := by
    rw [trJ_inv_expand]
    simp only [conjugateEquiv_comp, Category.assoc]
  rw [hs, p1, p2, p3, p4, p5, p6, p7, Category.id_comp, Category.comp_id]

end TrJ

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PrSqA =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step C-c, first half): `resRDerIso` is a base change morphism

**`resRDerIso_hom`**: EtLeray's `resRDerIso c h q Y` is `bcMorGen` of the cell `pushResBC c h`.
**`prsq_stepA`**: `(pullIsoRes c)_{R^q h Y} ≫ resRDerIso = bcMorSq (snd, c, h, fst) ≫ R^q fst ((pullIsoRes snd)_Y)`
(transport along `pullIsoRes`, cell identity `bcCell_res`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ] {V X P : Scheme.{u}} (c : V ⟶ X) [Etale c] (h : P ⟶ X)

/-- **`resRDerIso` is the base change morphism of `pushResBC`.** -/
theorem resRDerIso_hom (q : ℕ) (Y : EtSh Λ P) : (resRDerIso c h q Y).hom =
    bcMorGen (push h Λ) (push (pullback.fst c h) Λ) (res (pullback.snd c h) Λ) (res c Λ)
      (PushBC.pushResBC c h Λ).hom q Y := by
  exact resCore_eq (res (pullback.snd c h) Λ) (res c Λ) (PushBC.pushResBC c h Λ) q Y

/-- **Step A of `pullRDerSq = bcMorSq`**: the restriction part is the base change morphism of `(snd, c, h, fst)`. -/
theorem prsq_stepA (q : ℕ) (Y : EtSh Λ P) :
    (pullIsoRes c Λ).hom.app (((push h Λ).rightDerived q).obj Y) ≫ (resRDerIso c h q Y).hom =
      bcMorSq Λ (pullback.snd c h) c h (pullback.fst c h) pullback.condition q Y ≫
        ((push (pullback.fst c h) Λ).rightDerived q).map ((pullIsoRes (pullback.snd c h) Λ).hom.app Y) := by
  rw [resRDerIso_hom]
  unfold bcMorSq
  exact bcMorGen_transport _ _ _ _ _ _ (fun G => (bcCell_res c h G).symm) q Y

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PrSqV =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step C-c): the body of `pullRDerSq`

`pullRDerSq_eq'` states the definition's body (proved by `rfl`). It is kept alone in this file: the kernel
check of this `rfl` is the expensive step (inline statement proofs against the body's auxiliary `_proof_k`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

variable {P X V W : Scheme.{u}} {f : P ⟶ X} {g : V ⟶ X} [Etale g] {a : W ⟶ P} {b : W ⟶ V}

/-- **The body of `pullRDerSq`.** -/
theorem pullRDerSq_eq' (sq : IsPullback a b f g) (q : ℕ) (Y : EtSh Λ P) :
    pullRDerSq sq q Y = (pullIsoRes g Λ).app _ ≪≫ resRDerIso g f q Y ≪≫
      ((push (pullback.fst g f) Λ).rightDerived q).mapIso ((pullIsoRes (pullback.snd g f) Λ).app Y).symm ≪≫
      ((push (pullback.fst g f) Λ).rightDerived q).mapIso (pushPullIso sq.flip.isoPullback.hom _).symm ≪≫
      rightDerivedPushIso sq.flip.isoPullback.hom (pullback.fst g f) b sq.flip.isoPullback_hom_fst q _ ≪≫
      ((push b Λ).rightDerived q).mapIso
        ((pullCompIso Λ sq.flip.isoPullback.hom (pullback.snd g f)).symm.app Y ≪≫
          (pullCongr Λ sq.flip.isoPullback_hom_snd).app Y) :=
  rfl

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkV =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C): the body of `openKeyIso`

`openKeyIso_eq'` (`rfl`), alone in its file (kernel cost of the `rfl`).
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

theorem openKeyIso_eq' (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    openKeyIso c0 d q F = pullRDerSq (lsqP c0 d) q _ ≪≫
      ((push (pullback.snd c0.fbar g) Λ).rightDerived q).mapIso
        (pullPushSq (lsqZ c0 d) _ ≪≫ (push (bcI c0 (g := g)) Λ).mapIso
          (pullLshSq (lsqX c0 d) F ≪≫ (lsh (bcJ c0 (g := g)) Λ).mapIso ((pullIdIso Λ _).app F))) :=
  rfl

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

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

theorem keyIso_eq' {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x)) (q : ℕ) (F : EtSh Λ (pullback f0 g))
    [IsIso ((lshAdj d.j Λ).counit.app (midR c0 d q F))] :
    keyIso c0 d gZ hP q F = closedKeyIso c0 d q F ≪≫ (push d.i Λ).mapIso
      ((asIso ((lshAdj d.j Λ).counit.app (midR c0 d q F))).symm ≪≫
        (lsh d.j Λ).mapIso (((pullIsoRes d.j Λ).app (midR c0 d q F)).symm ≪≫ openKeyIso c0 d q F)) :=
  rfl

end KeyEq

section TMeq

end TMeq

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

/-- The `θ` datum of `openNat_gen'` for `openKeyIso`: the base-change family `bcMorSq`. -/
def knOpTh (q : ℕ) (G : EtSh Λ (pullback c0.fbar (d.i ≫ d.fbar))) : (pull d.j Λ).obj (((push (prZ c0 d) Λ).rightDerived q).obj G) ⟶ ((push (pullback.snd c0.fbar g) Λ).rightDerived q).obj ((pull (mapJ d c0.fbar) Λ).obj G) :=
  bcMorSq Λ (mapJ d c0.fbar) d.j (pullback.snd c0.fbar (d.i ≫ d.fbar)) (pullback.snd c0.fbar g) (lsqP c0 d).w.symm q G

/-- The `O` datum of `openNat_gen'`: `(openKeyIso c0 d q F).hom`, typed as the instantiated binder. -/
def knOpO (q : ℕ) (F : EtSh Λ (pullback f0 g)) : (pull d.j Λ).obj (((push (prZ c0 d) Λ).rightDerived q).obj ((push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F))) ⟶ (((lsh (bcJ c0 (g := g)) Λ) ⋙ (push (bcI c0 (g := g)) Λ)) ⋙ ((push (pullback.snd c0.fbar g) Λ).rightDerived q)).obj F :=
  (openKeyIso c0 d q F).hom

end KnOpA

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_TrBcB =====
section

/-!
# S4-EtArith-A, part P5a(ii): dimension shift on cocycle classes

* `cls_isoSc'_hom`, `cls_isoSc'_inv`, `cls_scHomologyMap`: classes of cocycles under `homologyIsoSc'` and
  `ShortComplex.homologyMap`;
* **`midIso_cls`**, **`dsIso_cls`**: the dimension shift `dsIso P R q` sends the class of a cocycle `k` of
  `R (shCx P)` in degree `q + 1` to the class of the same `k` in `R P`, degree `q + 2`;
* `shPresMap eC P : eC (shCx P) ⟶ shCx (ePres eC P)` (identity in each degree), a lift of `eQc eC P`;
  **`rder_eQc_cls`**: `R'^(q+1) (eQc eC P)` on classes of cocycles is the identity.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1

universe v u v' u' v'' u'' v''' u'''

section Cls

end Cls

section Mid

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {N : C} (P : InjectiveResolution N) (R : C ⥤ D) [R.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- **`midIso` on cocycle classes.** -/
@[reassoc]
theorem midIso_cls (q : ℕ) {Y : D} (k : Y ⟶ R.obj (P.cocomplex.X (q + 2)))
    (hk : k ≫ ((R.mapHomologicalComplex _).obj P.cocomplex).d (q + 2) (q + 2 + 1) = 0)
    (hk1 : k ≫ ((R.mapHomologicalComplex _).obj (shCx P)).d (q + 1) (q + 1 + 1) = 0) :
    ((R.mapHomologicalComplex _).obj (shCx P)).liftCycles k (q + 1 + 1) (CochainComplex.next ℕ (q + 1)) hk1 ≫
      ((R.mapHomologicalComplex _).obj (shCx P)).homologyπ (q + 1) ≫ (midIso P R q).hom =
    ((R.mapHomologicalComplex _).obj P.cocomplex).liftCycles k (q + 2 + 1) (CochainComplex.next ℕ (q + 2)) hk ≫
      ((R.mapHomologicalComplex _).obj P.cocomplex).homologyπ (q + 2) := by
  have hτ : k ≫ (scIso P R q).hom.τ₂ = k := Category.comp_id k
  have hx' : (k ≫ (scIso P R q).hom.τ₂) ≫
      (((R.mapHomologicalComplex _).obj P.cocomplex).sc' (q + 1) (q + 2) (q + 3)).g = 0 :=
    (congrArg (· ≫ (((R.mapHomologicalComplex _).obj P.cocomplex).sc' (q + 1) (q + 2) (q + 3)).g) hτ).trans hk
  simp only [midIso, Iso.trans_hom, Iso.symm_hom, ShortComplex.homologyMapIso_hom]
  refine (cls_isoSc'_hom_assoc ((R.mapHomologicalComplex _).obj (shCx P)) q (q + 1) (q + 2) _ _ k hk1 _).trans ?_
  refine (cls_scHomologyMap_assoc (scIso P R q).hom k _ hx' _).trans ?_
  refine (cls_isoSc'_inv ((R.mapHomologicalComplex _).obj P.cocomplex) (q + 1) (q + 2) (q + 3) _ _ (k ≫ (scIso P R q).hom.τ₂) hx').trans ?_
  exact congrArg (· ≫ _) (lc_congr ((R.mapHomologicalComplex _).obj P.cocomplex) (q + 2) (q + 3) _ hτ hx' hk)

/-- The differential of `R (shRes P)` in degree `q + 1` is that of `R P` in degree `q + 2`. -/
theorem shRes_mapHC_d (q : ℕ) : ((R.mapHomologicalComplex _).obj (shRes P).cocomplex).d (q + 1) (q + 1 + 1) =
    ((R.mapHomologicalComplex _).obj P.cocomplex).d (q + 2) (q + 2 + 1) := by
  change R.map ((shCx P).d (q + 1) (q + 2)) = R.map (P.cocomplex.d (q + 2) (q + 3))
  exact congrArg R.map (shCx_d' P q)

variable [HasInjectiveResolutions C]

set_option backward.isDefEq.respectTransparency false in
/-- **The dimension shift on cocycle classes.** -/
@[reassoc]
theorem dsIso_cls (q : ℕ) {Y : D} (k : Y ⟶ R.obj (P.cocomplex.X (q + 2)))
    (hk : k ≫ ((R.mapHomologicalComplex _).obj P.cocomplex).d (q + 2) (q + 2 + 1) = 0)
    (hk1 : k ≫ ((R.mapHomologicalComplex _).obj (shRes P).cocomplex).d (q + 1) (q + 1 + 1) = 0) :
    ((R.mapHomologicalComplex _).obj (shRes P).cocomplex).liftCycles k (q + 1 + 1)
        (CochainComplex.next ℕ (q + 1)) hk1 ≫
      ((R.mapHomologicalComplex _).obj (shRes P).cocomplex).homologyπ (q + 1) ≫
      ((shRes P).isoRightDerivedObj R (q + 1)).inv ≫ (dsIso P R q).hom =
    ((R.mapHomologicalComplex _).obj P.cocomplex).liftCycles k (q + 2 + 1) (CochainComplex.next ℕ (q + 2)) hk ≫
      ((R.mapHomologicalComplex _).obj P.cocomplex).homologyπ (q + 2) ≫ (P.isoRightDerivedObj R (q + 2)).inv := by
  rw [dsIso_hom, Iso.inv_hom_id_assoc]
  exact midIso_cls_assoc P R q k hk hk1 _

/-- The inverse dimension shift on cocycle classes. -/
theorem dsIso_cls_inv (q : ℕ) {Y : D} (k : Y ⟶ R.obj (P.cocomplex.X (q + 2)))
    (hk : k ≫ ((R.mapHomologicalComplex _).obj P.cocomplex).d (q + 2) (q + 2 + 1) = 0)
    (hk1 : k ≫ ((R.mapHomologicalComplex _).obj (shRes P).cocomplex).d (q + 1) (q + 1 + 1) = 0) :
    (((R.mapHomologicalComplex _).obj P.cocomplex).liftCycles k (q + 2 + 1) (CochainComplex.next ℕ (q + 2)) hk ≫
      ((R.mapHomologicalComplex _).obj P.cocomplex).homologyπ (q + 2) ≫ (P.isoRightDerivedObj R (q + 2)).inv) ≫
      (dsIso P R q).inv =
    ((R.mapHomologicalComplex _).obj (shRes P).cocomplex).liftCycles k (q + 1 + 1)
        (CochainComplex.next ℕ (q + 1)) hk1 ≫
      ((R.mapHomologicalComplex _).obj (shRes P).cocomplex).homologyπ (q + 1) ≫
      ((shRes P).isoRightDerivedObj R (q + 1)).inv :=
  (Iso.comp_inv_eq _).2 ((dsIso_cls P R q k hk hk1).symm.trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))

end Mid

section Sh

variable {C : Type u} [Category.{v} C] [Abelian C] {C' : Type u''} [Category.{v''} C'] [Abelian C']
  (eC : C ⥤ C') [eC.Additive] [PreservesFiniteLimits eC] [PreservesFiniteColimits eC]
  [eC.PreservesInjectiveObjects] {N : C} (P : InjectiveResolution N)

set_option backward.isDefEq.respectTransparency false in
/-- `eC (shCx P) ⟶ shCx (ePres eC P)`, the identity in each degree. -/
def shPresMap : (ePres eC (shRes P)).cocomplex ⟶ (shRes (ePres eC P)).cocomplex where
  f n := 𝟙 (eC.obj (P.cocomplex.X (n + 1)))
  comm' i j hij := by
    subst hij
    change 𝟙 _ ≫ (shCx (ePres eC P)).d i (i + 1) = eC.map ((shCx P).d i (i + 1)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, shCx_d, shCx_d]
    rfl

@[simp] theorem shPresMap_f (n : ℕ) : (shPresMap eC P).f n = 𝟙 (eC.obj (P.cocomplex.X (n + 1))) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem shPresMap_comm : (ePres eC (shRes P)).ι.f 0 ≫ (shPresMap eC P).f 0 =
    (eQc eC P).hom ≫ (shRes (ePres eC P)).ι.f 0 := by
  have h1 : (ePres eC (shRes P)).ι.f 0 = eC.map (dQ P) := (ePres_ι_f0 eC (shRes P)).trans (congrArg eC.map (ι_f0 P))
  have h2 : (shRes (ePres eC P)).ι.f 0 = dQ (ePres eC P) := ι_f0 (ePres eC P)
  have h3 : (eQc eC P).hom ≫ dQ (ePres eC P) = eC.map (dQ P) := by
    refine (cancel_epi (eC.map (cokernel.π (P.ι.f 0)))).1 ?_
    rw [map_π_eQc_assoc]
    exact (π_dQ (ePres eC P)).trans ((congrArg eC.map (π_dQ P)).symm.trans (eC.map_comp _ _))
  rw [h1, h2, h3, shPresMap_f]
  exact Category.comp_id _

variable {D' : Type u'''} [Category.{v'''} D'] [Abelian D'] (R' : C' ⥤ D') [R'.Additive]
  [HasInjectiveResolutions C']

set_option backward.isDefEq.respectTransparency false in
/-- **`R'^(q+1) (eQc eC P)` on cocycle classes.** -/
@[reassoc]
theorem rder_eQc_cls (q : ℕ) {Y : D'} (x : Y ⟶ R'.obj (eC.obj (P.cocomplex.X (q + 2))))
    (hx : x ≫ ((R'.mapHomologicalComplex _).obj (ePres eC (shRes P)).cocomplex).d (q + 1) (q + 1 + 1) = 0)
    (hx' : x ≫ ((R'.mapHomologicalComplex _).obj (shRes (ePres eC P)).cocomplex).d (q + 1) (q + 1 + 1) = 0) :
    ((R'.mapHomologicalComplex _).obj (ePres eC (shRes P)).cocomplex).liftCycles x (q + 1 + 1)
        (CochainComplex.next ℕ (q + 1)) hx ≫
      ((R'.mapHomologicalComplex _).obj (ePres eC (shRes P)).cocomplex).homologyπ (q + 1) ≫
      ((ePres eC (shRes P)).isoRightDerivedObj R' (q + 1)).inv ≫ (R'.rightDerived (q + 1)).map (eQc eC P).hom =
    ((R'.mapHomologicalComplex _).obj (shRes (ePres eC P)).cocomplex).liftCycles x (q + 1 + 1)
        (CochainComplex.next ℕ (q + 1)) hx' ≫
      ((R'.mapHomologicalComplex _).obj (shRes (ePres eC P)).cocomplex).homologyπ (q + 1) ≫
      ((shRes (ePres eC P)).isoRightDerivedObj R' (q + 1)).inv := by
  have hψ : x ≫ ((R'.mapHomologicalComplex _).map (shPresMap eC P)).f (q + 1) = x := by
    change x ≫ R'.map (𝟙 _) = x
    rw [R'.map_id]
    exact Category.comp_id x
  have hx2 : (x ≫ ((R'.mapHomologicalComplex _).map (shPresMap eC P)).f (q + 1)) ≫
      ((R'.mapHomologicalComplex _).obj (shRes (ePres eC P)).cocomplex).d (q + 1) (q + 1 + 1) = 0 :=
    (congrArg (· ≫ ((R'.mapHomologicalComplex _).obj (shRes (ePres eC P)).cocomplex).d (q + 1) (q + 1 + 1))
      hψ).trans hx'
  rw [InjectiveResolution.isoRightDerivedObj_inv_naturality (eQc eC P).hom _ _ (shPresMap eC P)
    (shPresMap_comm eC P) R' (q + 1), Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    reassoc_of% (liftCycles_homologyπ_homologyMap ((R'.mapHomologicalComplex _).map (shPresMap eC P)) (q + 1)
      (q + 1 + 1) (CochainComplex.next ℕ (q + 1)) x hx hx2)]
  exact congrArg (· ≫ _) (lc_congr ((R'.mapHomologicalComplex _).obj (shRes (ePres eC P)).cocomplex)
    (q + 1) (q + 1 + 1) _ hψ hx2 hx')

end Sh

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_LerA =====
section

/-!
# S4-EtArith-A, part P5b(i): the one-row Leray isomorphism is natural in the source `A`

For `u : A' ⟶ A`, `lerayRowEquiv_{A'} (u ∘ x) = L u ∘ lerayRowEquiv_A x` (left composition in `Ext`):
`edge_natA`, `row1Coker_natA`, `rowEquiv_natA`, **`lerayRowEquiv_natA`**.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable {A A' : D} (u : A' ⟶ A)

/-- `row1Coker` is natural in `A`. -/
theorem row1Coker_natA {N : C} (P : InjectiveResolution N)
    (hN : ∀ q : ℕ, IsZero ((R.rightDerived (q + 2)).obj N)) [Injective (R.obj N)] (m : ℕ)
    (x : Ext A (cokernel (Rπ P R)) m) :
    row1Coker adj A' P hN m ((Ext.mk₀ u).comp x (zero_add m)) =
      (Ext.mk₀ (L.map u)).comp (row1Coker adj A P hN m x) (zero_add (m + 1)) := by
  obtain ⟨y, rfl⟩ := beta1_surjective adj A P m x
  have e1 : (Ext.mk₀ u).comp (beta1 A P m y) (zero_add m) = beta1 A' P m ((Ext.mk₀ u).comp y (zero_add m)) := by
    rw [beta1_apply, beta1_apply, Ext.comp_assoc_of_third_deg_zero]
  rw [e1, row1Coker_beta1, row1Coker_beta1, phi1_apply, phi1_apply, edge_natA]
  exact Ext.comp_assoc _ _ _ _ _ (by omega)

/-- **`rowEquiv` is natural in `A`.** -/
theorem rowEquiv_natA : ∀ (j : ℕ) (N : C) (hI : Injective (R.obj N))
    (hN : ∀ q : ℕ, q ≠ j → IsZero ((R.rightDerived (q + 1)).obj N)) (m : ℕ)
    (x : Ext A ((R.rightDerived (j + 1)).obj N) m),
    rowEquiv adj A' j N hI hN m ((Ext.mk₀ u).comp x (zero_add m)) =
      (Ext.mk₀ (L.map u)).comp (rowEquiv adj A j N hI hN m x) (zero_add _)
  | 0, N, hI, hN, m, x => by
    have := hI
    show row1Coker adj A' (injectiveResolution N) (fun q => hN (q + 1) (by omega)) m
        (((Ext.mk₀ u).comp x (zero_add m)).comp (Ext.mk₀ (r1Iso (injectiveResolution N) R).hom) (add_zero m)) =
      (Ext.mk₀ (L.map u)).comp (row1Coker adj A (injectiveResolution N) (fun q => hN (q + 1) (by omega)) m
        (x.comp (Ext.mk₀ (r1Iso (injectiveResolution N) R).hom) (add_zero m))) (zero_add _)
    rw [Ext.comp_assoc_of_third_deg_zero]
    exact row1Coker_natA adj u _ _ m _
  | j + 1, N, hI, hN, m, x => by
    have := hI
    have : R.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
    show deltaEquiv (L.obj A') (injectiveResolution N) (m + j) (m + (j + 1 + 1)) (by omega)
        (rowEquiv adj A' j (Qc (injectiveResolution N))
          (injective_RQc (injectiveResolution N) R (hN 0 (by omega)))
          (fun q hq => (hN (q + 1) (by omega)).of_iso (dsIso (injectiveResolution N) R q)) m
          (((Ext.mk₀ u).comp x (zero_add m)).comp (Ext.mk₀ (dsIso (injectiveResolution N) R j).inv)
            (add_zero m))) =
      (Ext.mk₀ (L.map u)).comp (deltaEquiv (L.obj A) (injectiveResolution N) (m + j) (m + (j + 1 + 1))
        (by omega)
        (rowEquiv adj A j (Qc (injectiveResolution N))
          (injective_RQc (injectiveResolution N) R (hN 0 (by omega)))
          (fun q hq => (hN (q + 1) (by omega)).of_iso (dsIso (injectiveResolution N) R q)) m
          (x.comp (Ext.mk₀ (dsIso (injectiveResolution N) R j).inv) (add_zero m)))) (zero_add _)
    rw [Ext.comp_assoc_of_third_deg_zero, rowEquiv_natA j _ _ _ m]
    exact Ext.comp_assoc _ _ _ _ (by omega) (by omega)

/-- **`lerayRowEquiv` is natural in `A`**: `lerayRowEquiv_{A'} (u ∘ x) = L u ∘ lerayRowEquiv_A x`. -/
theorem lerayRowEquiv_natA : ∀ (i : ℕ) (N : C) (hN : ∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N))
    (m : ℕ) (x : Ext A ((R.rightDerived i).obj N) m),
    lerayRowEquiv adj A' i N hN m ((Ext.mk₀ u).comp x (zero_add m)) =
      (Ext.mk₀ (L.map u)).comp (lerayRowEquiv adj A i N hN m x) (zero_add _)
  | 0, N, hN, m, x => by
    show edge adj A' N m (((Ext.mk₀ u).comp x (zero_add m)).comp
        (Ext.mk₀ (R.rightDerivedZeroIsoSelf.app N).hom) (add_zero m)) =
      (Ext.mk₀ (L.map u)).comp (edge adj A N m (x.comp (Ext.mk₀ (R.rightDerivedZeroIsoSelf.app N).hom)
        (add_zero m))) (zero_add _)
    rw [Ext.comp_assoc_of_third_deg_zero]
    exact edge_natA adj u N m _
  | j + 1, N, hN, m, x => rowEquiv_natA adj u j N _ _ m x

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtLeray_TrC =====
section

/-!
# S4-EtLeray, part 25: row `1` under transport

With the transport data of `NatM` (`eC`, `eD` exact, `αL`, `αR`, counits compatible `hε`):
**`row1Coker_transport`**: `row1Coker` of `ePres P`, applied to `eD` of a class composed with the cokernel
comparison, is `tC` of `row1Coker` of `P`.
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
variable (αL : L ⋙ eC ≅ eD ⋙ L') (αR : R ⋙ eD ≅ eC ⋙ R')
variable (hε : ∀ N : C, L'.map (αR.hom.app N) ≫ adj'.counit.app (eC.obj N) =
  αL.inv.app (R.obj N) ≫ eC.map (adj.counit.app N))
variable (A : D)

theorem π_pc_c1 {N : C} (P : InjectiveResolution N) :
    eD.map (cokernel.π (Rπ P R)) ≫ (PreservesCokernel.iso eD (Rπ P R)).hom ≫ (c1 eC eD αR P).hom =
      αR.hom.app (Qc P) ≫ R'.map (eQc eC P).hom ≫ cokernel.π (Rπ (ePres eC P) R') := by
  rw [PreservesCokernel.π_iso_hom_assoc, π_c1, Category.assoc]

theorem beta1_transport {N : C} (P : InjectiveResolution N) (m : ℕ) (w : Ext A (R.obj (Qc P)) m) :
    ((beta1 A P m w).mapExactFunctor eD).comp
        (Ext.mk₀ ((PreservesCokernel.iso eD (Rπ P R)).hom ≫ (c1 eC eD αR P).hom)) (add_zero m) =
      beta1 (eD.obj A) (ePres eC P) m (R := R')
        ((tD eC eD αR A (Qc P) m w).comp (Ext.mk₀ (R'.map (eQc eC P).hom)) (add_zero m)) := by
  simp only [beta1_apply, tD, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rw [π_pc_c1]
  simp only [Category.assoc]

include hε in
/-- **Row `1` under transport.** -/
theorem row1Coker_transport {N : C} (P : InjectiveResolution N) [Injective (R.obj N)]
    (hN : ∀ q : ℕ, IsZero ((R.rightDerived (q + 2)).obj N)) [Injective (R'.obj (eC.obj N))]
    (hN' : ∀ q : ℕ, IsZero ((R'.rightDerived (q + 2)).obj (eC.obj N))) (m : ℕ)
    (t : Ext A (cokernel (Rπ P R)) m) :
    row1Coker adj' (eD.obj A) (ePres eC P) hN' m ((t.mapExactFunctor eD).comp
        (Ext.mk₀ ((PreservesCokernel.iso eD (Rπ P R)).hom ≫ (c1 eC eD αR P).hom)) (add_zero m)) =
      tC eC eD αL A N (m + 1) (row1Coker adj A P hN m t) := by
  obtain ⟨w, rfl⟩ := beta1_surjective adj A P m t
  rw [beta1_transport, row1Coker_beta1, row1Coker_beta1, phi1_apply, phi1_apply, edge_comp_mk₀,
    edge_transport adj adj' eC eD αL αR hε]
  exact (deltaQ_apply _ _ _ _ _ _).symm.trans ((deltaQ_ePres eC P _ m (m + 1) rfl _).trans
    (tC_comp_extClass eC eD αL A (presQ_shortExact P) m (edge adj A (Qc P) m w)).symm)

end RamanujanPetersson.EtLeray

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

theorem transport_succ_key (N : C) (j m : ℕ) (x : Ext A ((R.rightDerived (j + 1 + 1)).obj N) m) :
    ((x.mapExactFunctor eD).comp (Ext.mk₀ (trIso eC eD αR (j + 1 + 1) N).hom) (add_zero m)).comp
        (Ext.mk₀ (dsIso (injectiveResolution (eC.obj N)) R' j).inv) (add_zero m) =
      (((x.comp (Ext.mk₀ (dsIso (injectiveResolution N) R j).inv) (add_zero m)).mapExactFunctor eD).comp
        (Ext.mk₀ (trIso eC eD αR (j + 1) (Qc (injectiveResolution N))).hom) (add_zero m)).comp
        (Ext.mk₀ ((R'.rightDerived (j + 1)).map (eQcMap eC (injectiveResolution N)))) (add_zero m) := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀]
  rw [trIso_succ_dsIso]
  simp only [Category.assoc]

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtArith_A_TrBcC =====
section

/-!
# S4-EtArith-A, part P5a(iii): `trIso = bcMorGen`

* `cyc_tr`: a cocycle `k` of `R P` gives the cocycle `eD k ≫ αR` of `R' (ePres eC P)`;
* `succ_step`: the dimension-shift step of `trIso`, written with `bcMorGen`, is `bcMorGen` in the next degree;
* **`trIso_eq_bcMorGen`**: `(trIso eC eD αR i N).hom = bcMorGen R R' eC eD αR.hom i N` for every `i`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1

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

omit [EnoughInjectives C] [EnoughInjectives C'] [PreservesFiniteLimits R] [PreservesFiniteLimits R']
  [PreservesFiniteLimits eD] [PreservesFiniteColimits eD] in
set_option backward.isDefEq.respectTransparency false in
/-- A cocycle of `R P` gives a cocycle of `R' (ePres eC P)`. -/
theorem cyc_tr {N : C} (P : InjectiveResolution N) (p p' : ℕ) {Y : D}
    (k : Y ⟶ ((R.mapHomologicalComplex _).obj P.cocomplex).X p)
    (hk : k ≫ ((R.mapHomologicalComplex _).obj P.cocomplex).d p p' = 0) :
    (eD.map k ≫ αR.hom.app (P.cocomplex.X p)) ≫
      ((R'.mapHomologicalComplex _).obj (ePres eC P).cocomplex).d p p' = 0 := by
  have hn := αR.hom.naturality (P.cocomplex.d p p')
  simp only [Functor.comp_map] at hn
  change k ≫ R.map (P.cocomplex.d p p') = 0 at hk
  change (eD.map k ≫ αR.hom.app (P.cocomplex.X p)) ≫ R'.map (eC.map (P.cocomplex.d p p')) = 0
  rw [Category.assoc, ← hn, ← eD.map_comp_assoc, hk, Functor.map_zero, zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- `bcMorGen_ePres_cls`, followed by a morphism. -/
theorem bcMorGen_ePres_cls_assoc {N : C} (I : InjectiveResolution N) (p : ℕ) {Y : D}
    (k : Y ⟶ ((R.mapHomologicalComplex _).obj I.cocomplex).X p)
    (hk : k ≫ ((R.mapHomologicalComplex _).obj I.cocomplex).d p (p + 1) = 0)
    (hk2 : (eD.map k ≫ αR.hom.app (I.cocomplex.X p)) ≫
      ((R'.mapHomologicalComplex _).obj (ePres eC I).cocomplex).d p (p + 1) = 0)
    {Z : D'} (h : (R'.rightDerived p).obj (eC.obj N) ⟶ Z) :
    eD.map (((R.mapHomologicalComplex _).obj I.cocomplex).liftCycles k (p + 1) (CochainComplex.next ℕ p) hk ≫
        ((R.mapHomologicalComplex _).obj I.cocomplex).homologyπ p ≫ (I.isoRightDerivedObj R p).inv) ≫
      bcMorGen R R' eC eD αR.hom p N ≫ h =
    ((R'.mapHomologicalComplex _).obj (ePres eC I).cocomplex).liftCycles
        (eD.map k ≫ αR.hom.app (I.cocomplex.X p)) (p + 1) (CochainComplex.next ℕ p) hk2 ≫
      ((R'.mapHomologicalComplex _).obj (ePres eC I).cocomplex).homologyπ p ≫
      ((ePres eC I).isoRightDerivedObj R' p).inv ≫ h :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) (bcMorGen_ePres_cls eC eD αR I p k hk hk2)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

set_option backward.isDefEq.respectTransparency false in
/-- **The dimension-shift step**, in the `bcMorGen` calculus. -/
theorem succ_step {N : C} (I : InjectiveResolution N) (j : ℕ) :
    eD.map (dsIso I R j).inv ≫ bcMorGen R R' eC eD αR.hom (j + 1) (Qc I) ≫
      (R'.rightDerived (j + 1)).map (eQc eC I).hom ≫ (dsIso (ePres eC I) R' j).hom =
    bcMorGen R R' eC eD αR.hom (j + 2) N := by
  have hkI : ((R.mapHomologicalComplex _).obj I.cocomplex).iCycles (j + 2) ≫
      ((R.mapHomologicalComplex _).obj I.cocomplex).d (j + 2) (j + 2 + 1) = 0 :=
    ((R.mapHomologicalComplex _).obj I.cocomplex).iCycles_d _ _
  have hlc : ((R.mapHomologicalComplex _).obj I.cocomplex).liftCycles
      (((R.mapHomologicalComplex _).obj I.cocomplex).iCycles (j + 2)) (j + 2 + 1)
      (CochainComplex.next ℕ (j + 2)) hkI = 𝟙 _ := by
    rw [← cancel_mono (((R.mapHomologicalComplex _).obj I.cocomplex).iCycles (j + 2)),
      HomologicalComplex.liftCycles_i, Category.id_comp]
  have hE : Epi (eD.map (((R.mapHomologicalComplex _).obj I.cocomplex).liftCycles
      (((R.mapHomologicalComplex _).obj I.cocomplex).iCycles (j + 2)) (j + 2 + 1)
      (CochainComplex.next ℕ (j + 2)) hkI ≫ ((R.mapHomologicalComplex _).obj I.cocomplex).homologyπ (j + 2) ≫
      (I.isoRightDerivedObj R (j + 2)).inv)) := by
    rw [hlc, Category.id_comp]
    infer_instance
  have hk1 : ((R.mapHomologicalComplex _).obj I.cocomplex).iCycles (j + 2) ≫
      ((R.mapHomologicalComplex _).obj (shRes I).cocomplex).d (j + 1) (j + 1 + 1) = 0 :=
    (congrArg (((R.mapHomologicalComplex _).obj I.cocomplex).iCycles (j + 2) ≫ ·) (shRes_mapHC_d I R j)).trans hkI
  have hxI := cyc_tr eC eD αR I (j + 2) (j + 2 + 1) _ hkI
  have hxS := cyc_tr eC eD αR (shRes I) (j + 1) (j + 1 + 1)
    (((R.mapHomologicalComplex _).obj I.cocomplex).iCycles (j + 2)) hk1
  have hxS' : (eD.map (((R.mapHomologicalComplex _).obj I.cocomplex).iCycles (j + 2)) ≫
      αR.hom.app ((shRes I).cocomplex.X (j + 1))) ≫
      ((R'.mapHomologicalComplex _).obj (shRes (ePres eC I)).cocomplex).d (j + 1) (j + 1 + 1) = 0 :=
    (congrArg (_ ≫ ·) (shRes_mapHC_d (ePres eC I) R' j)).trans hxI
  refine (cancel_epi (eD.map (((R.mapHomologicalComplex _).obj I.cocomplex).liftCycles
      (((R.mapHomologicalComplex _).obj I.cocomplex).iCycles (j + 2)) (j + 2 + 1)
      (CochainComplex.next ℕ (j + 2)) hkI ≫ ((R.mapHomologicalComplex _).obj I.cocomplex).homologyπ (j + 2) ≫
      (I.isoRightDerivedObj R (j + 2)).inv))).1 ?_
  exact (eD.map_comp_assoc _ _ _).symm.trans
    ((congrArg (fun z => eD.map z ≫ _) (dsIso_cls_inv I R j _ hkI hk1)).trans
    ((bcMorGen_ePres_cls_assoc eC eD αR (shRes I) (j + 1) _ hk1 hxS _).trans
    ((rder_eQc_cls_assoc eC I R' j _ hxS hxS' _).trans
    ((dsIso_cls (ePres eC I) R' j _ hxI hxS').trans
    (bcMorGen_ePres_cls eC eD αR I (j + 2) _ hkI hxI).symm))))

/-- **`trIso` is the generic base-change morphism** in every degree. -/
theorem trIso_eq_bcMorGen : ∀ (i : ℕ) (N : C), (trIso eC eD αR i N).hom = bcMorGen R R' eC eD αR.hom i N
  | 0, N => trIso_zero_eq eC eD αR N
  | 1, N => trIso_one_eq eC eD αR N
  | j + 2, N => by
    have h0 : (trIso eC eD αR (j + 2) N).hom = eD.map (dsIso (injectiveResolution N) R j).inv ≫
        (trIso eC eD αR (j + 1) (Qc (injectiveResolution N))).hom ≫
        (R'.rightDerived (j + 1)).map (eQc eC (injectiveResolution N)).hom ≫
        (dsIso (ePres eC (injectiveResolution N)) R' j).hom := rfl
    rw [h0, trIso_eq_bcMorGen (j + 1) (Qc (injectiveResolution N))]
    exact succ_step eC eD αR (injectiveResolution N) j

end RamanujanPetersson.EtArithA

end

end


