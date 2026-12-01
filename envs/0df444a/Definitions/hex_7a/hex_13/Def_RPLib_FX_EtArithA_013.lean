-- Prove2me | Definitions.hex_7a.hex_13.Def_RPLib_FX_EtArithA_013
-- name    : RPLib_FX_EtArithA_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:56:06.645302+00:00
-- url     : https://prove2.me/theorems/7a13850b-0a0a-50eb-b0bc-cfb9ad12ab08
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 013
-- statement:
--   File 013 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_KsCon`: S4-EtArith-A, part KEY-SIGMA: the concrete σ-square of `keyIso` in `extTr` form
--   * `S4.Def_RP_EtArith_A_KsE`: S4-EtArith-A, part P5e: KEY-SIGMA in `prod.ext` spelling
--   * `S4.Def_RP_EtArith_A_KeyMI`: S4-EtArith-A, part P5e (step E3): the morphism identity behind `hcLerayEquiv_arithHc`
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_bf.hex_26.Def_RPLib_FX_EtArithA_012

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 013

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_KsCon`: S4-EtArith-A, part KEY-SIGMA: the concrete σ-square of `keyIso` in `extTr` form
* `S4.Def_RP_EtArith_A_KsE`: S4-EtArith-A, part P5e: KEY-SIGMA in `prod.ext` spelling
* `S4.Def_RP_EtArith_A_KeyMI`: S4-EtArith-A, part P5e (step E3): the morphism identity behind `hcLerayEquiv_arithHc`
-/

set_option autoImplicit false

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

/-- **KEY-SIGMA** (concrete σ-data, `extTr` form). -/
theorem keySigmaC {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    (pull dd.eP.hom Λ).map (keyIso c0 d gZ hP q F).hom ≫
        (extTr dd Λ).hom.app (((c0.baseChange g).Rshriek Λ q).obj F) ≫
        (d.ext Λ).map (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ q).obj F))
          (Y := ((c0.baseChange g).Rshriek Λ q).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
          ((cptTr (cptIsoBC d0 dd.eX hg) Λ q).hom.app F) =
      bcMorSq Λ (sigP c0 d d0 dd hB) dd.eP.hom (pullback.snd c0.fbar d.fbar) (pullback.snd c0.fbar d.fbar)
          (sig_wg' c0 d d0 dd hB) q ((push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)) ≫
        ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).map
          (X := (pull (sigP c0 d d0 dd hB) Λ).obj ((push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)))
          (Y := (push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))
          ((extTr (cptIsoProd d0 dd hB) Λ).hom.app F :) ≫
        (keyIso c0 d gZ hP q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)).hom := by
  rw [extTr_hom_app dd, trI_hom_app]
  refine (lhsC_gen (lsh d.j Λ) (push d.i Λ) _ _ _ _).trans ((keySigma c0 d d0 dd hB hg (sig_wg c0 d d0 dd hB)
    (sig_wP c0 d d0 dd hB) (sig_wc c0 d d0 dd hB hg) (sig_wq c0 d d0 dd hB hg) (sig_wpi c0 d d0 dd hB)
    (sig_wι c0 d d0 dd hB) (sig_wg' c0 d d0 dd hB) gZ hP q F (trJ Λ (cptIsoProd d0 dd hB))
    (trJ_inv_eq (cptIsoProd d0 dd hB))).trans ?_)
  exact (rhsC_gen _ _ _ _ (extTrP_eq c0 d d0 dd hB hg F) _).symm

end KsCon

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsE =====
section

/-!
# S4-EtArith-A, part P5e: KEY-SIGMA in `prod.ext` spelling

**`keySigmaE`**: `keySigmaC` with `N₀ = (c0.prod d).ext F` and `σ_P = dP.eP` (instead of `prodI_*(prodJ_! F)`
and `sigP`), the spelling of `keyIso`, `arithE_eq` and `hcLerayEquiv`.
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

section KsE

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)

/-- **KEY-SIGMA** in `prod.ext` spelling. -/
theorem keySigmaE {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    (pull dd.eP.hom Λ).map (keyIso c0 d gZ hP q F).hom ≫
        (extTr dd Λ).hom.app (((c0.baseChange g).Rshriek Λ q).obj F) ≫
        (d.ext Λ).map (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ q).obj F))
          (Y := ((c0.baseChange g).Rshriek Λ q).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
          ((cptTr (cptIsoBC d0 dd.eX hg) Λ q).hom.app F) =
      bcMorSq Λ (cptIsoProd d0 dd hB).eP.hom dd.eP.hom (pullback.snd c0.fbar d.fbar) (pullback.snd c0.fbar d.fbar)
          (sig_wg' c0 d d0 dd hB) q (((c0.prod d).ext Λ).obj F) ≫
        ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).map
          (X := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj F))
          (Y := ((c0.prod d).ext Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
          ((extTr (cptIsoProd d0 dd hB) Λ).hom.app F) ≫
        (keyIso c0 d gZ hP q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)).hom :=
  keySigmaC c0 d d0 dd hB hg gZ hP q F

end KsE

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KeyMI =====
section

/-!
# S4-EtArith-A, part P5e (step E3): the morphism identity behind `hcLerayEquiv_arithHc`

* `miGen`: from `P(κ) ≫ e ≫ G(c) = b ≫ R(r) ≫ κ'` and `κ' ≫ G(s) = R(t) ≫ κ`,
  `e ≫ G(c ≫ s) ≫ κ⁻¹ = P(κ⁻¹) ≫ b ≫ R(r ≫ t)`;
* **`keyMI`**: with `R = rshriekW dbc q W`, `κ = keyIso q W.G`:
  `extTrApp dd R.G ≫ d.ext(R.φ) ≫ κ⁻¹ = σ_P^*(κ⁻¹) ≫ bcMorSq(dP.eP, dd.eP) ≫ R^q π_*(extTrApp dP W.G ≫ prod.ext(W.φ))`
  (`keySigmaC` + `keyIso_natural` at `a := W.φ`).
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

section MIGen

end MIGen

variable {Λ : Type u} [CommRing Λ]

section KeyMI

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)

/-- **The morphism identity (E3)**, in the native spelling of `keySigmaE` / `keyIso_natural`
(`e ≫ G(c ≫ s) ≫ κ⁻¹ = P(κ⁻¹) ≫ b ≫ R(r ≫ t)`; every object fixed explicitly). -/
theorem keyMI {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (q : ℕ) (W : WeilSh Λ (cptIsoBC d0 dd.eX hg).eX) :
    CategoryStruct.comp (X := (pull dd.eP.hom Λ).obj ((d.ext Λ).obj (((c0.baseChange g).Rshriek Λ q).obj W.G)))
      (Y := (d.ext Λ).obj ((pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ q).obj W.G)))
      ((extTr dd Λ).hom.app (((c0.baseChange g).Rshriek Λ q).obj W.G))
      (CategoryStruct.comp (Y := (d.ext Λ).obj (((c0.baseChange g).Rshriek Λ q).obj W.G))
        ((d.ext Λ).map (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ q).obj W.G))
          (Y := ((c0.baseChange g).Rshriek Λ q).obj W.G)
          (CategoryStruct.comp (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ q).obj W.G))
            (Y := ((c0.baseChange g).Rshriek Λ q).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
            (Z := ((c0.baseChange g).Rshriek Λ q).obj W.G)
            ((cptTr (cptIsoBC d0 dd.eX hg) Λ q).hom.app W.G) (((c0.baseChange g).Rshriek Λ q).map W.φ.hom)))
        (keyIso c0 d gZ hP q W.G).inv) =
      CategoryStruct.comp
        (Y := (pull dd.eP.hom Λ).obj (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj
          (((c0.prod d).ext Λ).obj W.G)))
        ((pull dd.eP.hom Λ).map (keyIso c0 d gZ hP q W.G).inv)
        (CategoryStruct.comp
          (Y := ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj
            ((pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G)))
          (bcMorSq Λ (cptIsoProd d0 dd hB).eP.hom dd.eP.hom (pullback.snd c0.fbar d.fbar)
            (pullback.snd c0.fbar d.fbar) (sig_wg' c0 d d0 dd hB) q (((c0.prod d).ext Λ).obj W.G))
          (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).map
            (X := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))
            (Y := ((c0.prod d).ext Λ).obj W.G)
            (CategoryStruct.comp (X := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))
              (Y := ((c0.prod d).ext Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
              (Z := ((c0.prod d).ext Λ).obj W.G)
              ((extTr (cptIsoProd d0 dd hB) Λ).hom.app W.G) (((c0.prod d).ext Λ).map W.φ.hom)))) :=
  miGen (pull dd.eP.hom Λ) (d.ext Λ) ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q)
    (X1 := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ q).obj W.G))
    (X2 := ((c0.baseChange g).Rshriek Λ q).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
    (X3 := ((c0.baseChange g).Rshriek Λ q).obj W.G)
    (Y1 := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))
    (Y2 := ((c0.prod d).ext Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
    (Y3 := ((c0.prod d).ext Λ).obj W.G)
    (keyIso c0 d gZ hP q W.G) (keyIso c0 d gZ hP q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
    ((extTr dd Λ).hom.app (((c0.baseChange g).Rshriek Λ q).obj W.G))
    ((cptTr (cptIsoBC d0 dd.eX hg) Λ q).hom.app W.G) (((c0.baseChange g).Rshriek Λ q).map W.φ.hom)
    (bcMorSq Λ (cptIsoProd d0 dd hB).eP.hom dd.eP.hom (pullback.snd c0.fbar d.fbar) (pullback.snd c0.fbar d.fbar)
      (sig_wg' c0 d d0 dd hB) q (((c0.prod d).ext Λ).obj W.G))
    ((extTr (cptIsoProd d0 dd hB) Λ).hom.app W.G) (((c0.prod d).ext Λ).map W.φ.hom)
    (keySigmaE c0 d d0 dd hB hg gZ hP q W.G) (keyIso_natural c0 d gZ hP q W.φ.hom)

end KeyMI

end RamanujanPetersson.EtArithA

end

end


