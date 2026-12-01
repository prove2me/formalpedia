-- Prove2me | Definitions.hex_07.hex_5a.Def_RPLib_FX_EtArithA_015
-- name    : RPLib_FX_EtArithA_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T21:01:38.363581+00:00
-- url     : https://prove2.me/theorems/075ac0b1-227a-5db3-adec-b5ed21dc4717
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 015
-- statement:
--   File 015 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_ArHL`: S4-EtArith-A, part P5-FROB (step E5): the one-row compact Leray isomorphism commutes with Frobenius
--   * `S4.Def_RP_EtArith_A_ArHF`: S4-EtArith-A, part P5-FROB (step E5e): the geometric Frobenius form
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_f8.hex_91.Def_RPLib_FX_EtLerayHcL_002
import Definitions.hex_25.hex_19.Def_RPLib_FX_EtArithA_014

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 015

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_ArHL`: S4-EtArith-A, part P5-FROB (step E5): the one-row compact Leray isomorphism commutes with Frobenius
* `S4.Def_RP_EtArith_A_ArHF`: S4-EtArith-A, part P5-FROB (step E5e): the geometric Frobenius form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_ArHL =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5): the one-row compact Leray isomorphism commutes with Frobenius

* `symmConj` (generic): conjugating an intertwining equation by `Hp.symm`;
* **`hcLerayEquiv_arithHc`**: for σ-data `d0 : CptIso c0 c0`, `dd : CptIso d d` over a common `σ_S`,
  `dbc = cptIsoBC d0 dd.eX hg`, `dP = cptIsoProd d0 dd hB` and a Weil sheaf `W` on `X0 ×_S Y`,
  `hcLerayEquiv (arithHc dd (rshriekW dbc i W) m x) = arithHc dP W (m + i) (hcLerayEquiv x)`;
* `hcLerayEquiv_frobHc` (geometric Frobenius `frobHc = arithHc⁻¹`) is in `Def_RP_EtArith_A_ArHF`.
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

section SC

end SC

section ArHL

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)

/-- **P5-FROB: the one-row compact Leray isomorphism commutes with the arithmetic Frobenius.** -/
theorem hcLerayEquiv_arithHc {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (i : ℕ) (W : WeilSh Λ (cptIsoBC d0 dd.eX hg).eX)
    (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj W.G)) (m : ℕ)
    (x : d.Hc Λ Set.univ (rshriekW (cptIsoBC d0 dd.eX hg) i W).G m) :
    hcLerayEquiv c0 d gZ hP W.G i hF m (arithHc dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m x) =
      arithHc (cptIsoProd d0 dd hB) W (m + i) (hcLerayEquiv c0 d gZ hP W.G i hF m x) := by
  have hN : ∀ q : ℕ, q ≠ i → IsZero (((push (prodPr c0 d) Λ).rightDerived q).obj
      (((c0.prod d).ext Λ).obj W.G)) :=
    fun q hq => IsZero.of_iso (Functor.map_isZero _ (hF q hq)) (keyIso c0 d gZ hP q W.G)
  have hN' : ∀ q : ℕ, q ≠ i → IsZero (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj
      ((pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))) := fun q hq =>
    (hN q hq).of_iso (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).mapIso
      ((extTr (cptIsoProd d0 dd hB) Λ).app W.G ≪≫ ((c0.prod d).ext Λ).mapIso W.φ))
  calc hcLerayEquiv c0 d gZ hP W.G i hF m ((arithHc dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m) x)
      = (hcUnivExtEquiv (c0.prod d) W.G (m + i)).symm
          ((lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m)
          ((Hiso Λ (keyIso c0 d gZ hP i W.G).symm m) ((hcUnivExtEquiv d (((c0.baseChange g).Rshriek Λ i).obj W.G) m)
            ((arithHc dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m) x)))) := rfl
    _ = (hcUnivExtEquiv (c0.prod d) W.G (m + i)).symm
          ((lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m)
          ((Hiso Λ (keyIso c0 d gZ hP i W.G).symm m) ((arithE dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m)
            ((hcUnivExtEquiv d (((c0.baseChange g).Rshriek Λ i).obj W.G) m) x)))) :=
        congrArg (fun z => (hcUnivExtEquiv (c0.prod d) W.G (m + i)).symm
            ((lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m) ((Hiso Λ (keyIso c0 d gZ hP i W.G).symm m) z)))
          (hcUniv_arithHc dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m x)
    _ = (hcUnivExtEquiv (c0.prod d) W.G (m + i)).symm
          ((arithE (cptIsoProd d0 dd hB) W (m + i))
          ((lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m) ((Hiso Λ (keyIso c0 d gZ hP i W.G).symm m)
            ((hcUnivExtEquiv d (((c0.baseChange g).Rshriek Λ i).obj W.G) m) x)))) :=
        congrArg (hcUnivExtEquiv (c0.prod d) W.G (m + i)).symm
          (hcLerayCore c0 d d0 dd hB hg gZ hP i W hN hN' m ((hcUnivExtEquiv d (((c0.baseChange g).Rshriek Λ i).obj W.G) m) x))
    _ = (arithHc (cptIsoProd d0 dd hB) W (m + i))
          ((hcUnivExtEquiv (c0.prod d) W.G (m + i)).symm ((lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m)
          ((Hiso Λ (keyIso c0 d gZ hP i W.G).symm m) ((hcUnivExtEquiv d (((c0.baseChange g).Rshriek Λ i).obj W.G) m) x)))) :=
        symmConj (hcUnivExtEquiv (c0.prod d) W.G (m + i)) (arithHc (cptIsoProd d0 dd hB) W (m + i))
          (arithE (cptIsoProd d0 dd hB) W (m + i))
          (hcUniv_arithHc (cptIsoProd d0 dd hB) W (m + i)) _
    _ = (arithHc (cptIsoProd d0 dd hB) W (m + i)) (hcLerayEquiv c0 d gZ hP W.G i hF m x) := rfl

end ArHL

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArHF =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5e): the geometric Frobenius form

**`hcLerayEquiv_frobHc`**: the one-row compact Leray isomorphism commutes with `frobHc = arithHc⁻¹`
(from `hcLerayEquiv_arithHc`, file split for the 60 user-s rule).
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

section E5GenS

end E5GenS

section ArHL

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)

/-- **P5-FROB, geometric Frobenius form** (`frobHc = arithHc⁻¹`). -/
theorem hcLerayEquiv_frobHc {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (i : ℕ) (W : WeilSh Λ (cptIsoBC d0 dd.eX hg).eX)
    (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj W.G)) (m : ℕ)
    (x : d.Hc Λ Set.univ (rshriekW (cptIsoBC d0 dd.eX hg) i W).G m) :
    hcLerayEquiv c0 d gZ hP W.G i hF m (frobHc dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m x) =
      frobHc (cptIsoProd d0 dd hB) W (m + i) (hcLerayEquiv c0 d gZ hP W.G i hF m x) :=
  e5GenSymm (hcLerayEquiv c0 d gZ hP W.G i hF m) _ _
    (hcLerayEquiv_arithHc c0 d d0 dd hB hg gZ hP i W hF m) x

end ArHL

end RamanujanPetersson.EtArithA

end

end


