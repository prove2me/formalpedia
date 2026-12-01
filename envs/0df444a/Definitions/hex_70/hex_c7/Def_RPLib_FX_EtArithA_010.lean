-- Prove2me | Definitions.hex_70.hex_c7.Def_RPLib_FX_EtArithA_010
-- name    : RPLib_FX_EtArithA_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:49:36.811957+00:00
-- url     : https://prove2.me/theorems/70c70ea3-3259-521b-bd1d-7d1fd284332e
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 010
-- statement:
--   File 010 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_KnCl`: S4-EtArith-A, part P5d (1/3): `closedKeyIso_natural`
--   * `S4.Def_RP_EtArith_A_ArHT`: S4-EtArith-A, part P5e (step E1a): `hcTr` against `trE`
--   * `S4.Def_RP_EtArith_A_ArHU`: S4-EtArith-A, part P5e (step E1): `arithHc` in `ext` form
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_0e.hex_11.Def_RPLib_FX_EtArithA_005
import Definitions.hex_63.hex_b6.Def_RPLib_FX_EtArithA_008

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 010

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_KnCl`: S4-EtArith-A, part P5d (1/3): `closedKeyIso_natural`
* `S4.Def_RP_EtArith_A_ArHT`: S4-EtArith-A, part P5e (step E1a): `hcTr` against `trE`
* `S4.Def_RP_EtArith_A_ArHU`: S4-EtArith-A, part P5e (step E1): `arithHc` in `ext` form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_KnCl =====
section

/-!
# S4-EtArith-A, part P5d (1/3): `closedKeyIso_natural`

`closedKeyIso F ≫ d.i_*(M_q a) = R^q π_*(prod.ext a) ≫ closedKeyIso F'`
(`closedKeyIso_eq` + `closedGen_natural`, via `closedNat_gen`).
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

section KnCl

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- `closedKeyIso` is natural in `F`. -/
theorem closedKeyIso_natural (q : ℕ) {F F' : EtSh Λ (pullback f0 g)} (a : F ⟶ F') :
    (closedKeyIso c0 d q F).hom ≫
        (push d.i Λ).map (((push (prZ c0 d) Λ).rightDerived q).map ((push (iP c0 d) Λ).map ((lsh (prodJ c0 d) Λ).map a))) =
      ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).map (((c0.prod d).ext Λ).map a) ≫
        (closedKeyIso c0 d q F').hom :=
  closedNat_gen (lsh (prodJ c0 d) Λ) (push (prodI c0 d) Λ) ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q)
    (push d.i Λ) a _ _ _ _ _ (closedKeyIso_eq c0 d q F) (closedKeyIso_eq c0 d q F')
    (closedGen_natural (iP c0 d) (iD c0 d) (prodI c0 d) (iP_comp c0 d) (pullback.snd c0.fbar d.fbar)
      (prZ c0 d) d.i (iD_snd c0 d) q ((lsh (prodJ c0 d) Λ).map a))

end KnCl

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

/-- `hcTr` is `trE` on the cut sheaf followed by the cut comparison (generic `trGen`, term mode). -/
theorem hcTr_eq_trE (G : EtSh Λ X) (n : ℕ) (x : c.Hc Λ Set.univ G n) :
    hcTr d Λ G n x = Hmap Λ ((c.ext Λ).map ((pull d.eX.hom Λ).map (cutUnivIso G).hom ≫
      (cutUnivIso ((pull d.eX.hom Λ).obj G)).inv)) n (trE d (cut Λ Set.univ G) n x) :=
  trGen _ (Hiso Λ (cutTrIso d Λ G) n) (Hiso Λ (extTrApp d Λ (cut Λ Set.univ G)) n) _ (hcTr_hI d G n) x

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

/-- **The arithmetic Frobenius on `H^n_c` in `ext` form.** -/
theorem hcUniv_arithHc (A : WeilSh Λ d.eX) (n : ℕ) (x : c.Hc Λ Set.univ A.G n) :
    hcUnivExtEquiv c A.G n (arithHc d A n x) = arithE d A n (hcUnivExtEquiv c A.G n x) :=
  calc hcUnivExtEquiv c A.G n (arithHc d A n x)
      = hcUnivExtEquiv c A.G n (hcIso Λ c A.φ n (hcTr d Λ A.G n x)) :=
        congrArg (hcUnivExtEquiv c A.G n) (AddEquiv.trans_apply (hcTr d Λ A.G n) (hcIso Λ c A.φ n) x)
    _ = Hmap Λ ((c.ext Λ).map ((cutUnivIso ((pull d.eX.hom Λ).obj A.G)).hom ≫ A.φ.hom)) n (hcTr d Λ A.G n x) :=
        hcUniv_hcIso A.φ n _
    _ = Hmap Λ ((c.ext Λ).map ((cutUnivIso ((pull d.eX.hom Λ).obj A.G)).hom ≫ A.φ.hom)) n
          (Hmap Λ ((c.ext Λ).map ((pull d.eX.hom Λ).map (cutUnivIso A.G).hom ≫
            (cutUnivIso ((pull d.eX.hom Λ).obj A.G)).inv)) n (trE d (cut Λ Set.univ A.G) n x)) :=
        congrArg (Hmap Λ _ n) (hcTr_eq_trE d A.G n x)
    _ = Hmap Λ ((c.ext Λ).map ((pull d.eX.hom Λ).map (cutUnivIso A.G).hom ≫
            (cutUnivIso ((pull d.eX.hom Λ).obj A.G)).inv) ≫
          (c.ext Λ).map ((cutUnivIso ((pull d.eX.hom Λ).obj A.G)).hom ≫ A.φ.hom)) n
          (trE d (cut Λ Set.univ A.G) n x) := Hmap_Hmap Λ _ _ n _
    _ = Hmap Λ ((c.ext Λ).map ((pull d.eX.hom Λ).map (cutUnivIso A.G).hom) ≫ (c.ext Λ).map A.φ.hom) n
          (trE d (cut Λ Set.univ A.G) n x) :=
        congrArg (fun φ' => Hmap Λ φ' n (trE d (cut Λ Set.univ A.G) n x)) (hcUniv_mor d A)
    _ = Hmap Λ ((c.ext Λ).map A.φ.hom) n (Hmap Λ ((c.ext Λ).map ((pull d.eX.hom Λ).map (cutUnivIso A.G).hom)) n
          (trE d (cut Λ Set.univ A.G) n x)) := (Hmap_Hmap Λ _ _ n _).symm
    _ = Hmap Λ ((c.ext Λ).map A.φ.hom) n (trE d A.G n (Hmap Λ ((c.ext Λ).map (cutUnivIso A.G).hom) n x)) :=
        congrArg (Hmap Λ _ n) (trE_natural d (cutUnivIso A.G).hom n x).symm
    _ = Hiso Λ ((c.ext Λ).mapIso A.φ) n (trE d A.G n (Hiso Λ ((c.ext Λ).mapIso (cutUnivIso A.G)) n x)) :=
        ((congrArg (fun z => Hmap Λ ((c.ext Λ).map A.φ.hom) n (trE d A.G n z))
          (Hiso_eq_Hmap ((c.ext Λ).mapIso (cutUnivIso A.G)) n x).symm).trans
          (Hiso_eq_Hmap ((c.ext Λ).mapIso A.φ) n _).symm)
    _ = arithE d A n (hcUnivExtEquiv c A.G n x) :=
        (AddEquiv.trans_apply (trE d A.G n) (Hiso Λ ((c.ext Λ).mapIso A.φ) n) _).symm

end ArHU

end RamanujanPetersson.EtArithA

end

end


