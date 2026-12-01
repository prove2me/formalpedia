-- Prove2me | Definitions.hex_25.hex_19.Def_RPLib_FX_EtArithA_014
-- name    : RPLib_FX_EtArithA_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:58:49.660611+00:00
-- url     : https://prove2.me/theorems/251921eb-f787-568a-916e-bb379a192567
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 014
-- statement:
--   File 014 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_ArCore`: S4-EtArith-A, part P5e (step E4): the Frobenius core of `hcLerayEquiv_arithHc` (`Ext` form)
--   * `S4.Def_RP_EtArith_A_ArHC`: S4-EtArith-A, part P5-FROB (step E5c): the E5 core square
--   * `S4.Def_RP_EtArith_A_ArHCo`: S4-EtArith-A, part P5-FROB (step E5c): the E5 core square, `⇑` spelling
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_7a.hex_13.Def_RPLib_FX_EtArithA_013

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 014

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_ArCore`: S4-EtArith-A, part P5e (step E4): the Frobenius core of `hcLerayEquiv_arithHc` (`Ext` form)
* `S4.Def_RP_EtArith_A_ArHC`: S4-EtArith-A, part P5-FROB (step E5c): the E5 core square
* `S4.Def_RP_EtArith_A_ArHCo`: S4-EtArith-A, part P5-FROB (step E5c): the E5 core square, `⇑` spelling
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_ArCore =====
section

/-!
# S4-EtArith-A, part P5e (step E4): the Frobenius core of `hcLerayEquiv_arithHc` (`Ext` form)

* `arCoreGen` (generic `Ext` algebra): from the morphism identity `a ≫ κ⁻¹ = P₁(κ⁻¹) ≫ b ≫ r`, the
  naturality `L₀(x ∘ r) = L₁(x) ∘ T` and the transport `L₁((U₁ ∘ P₁ x) ∘ b) = U₂ ∘ P₂(L₀ x)`:
  `L₀(((U₁ ∘ P₁ y) ∘ a) ∘ κ⁻¹) = (U₂ ∘ P₂(L₀(y ∘ κ⁻¹))) ∘ T`;
* **`arithCore`**: the instance with `L₀ = lerayPushEquiv` body at `N₀ = prod.ext W.G`, `a`, `T` the `arithE_eq`
  morphisms of `rshriekW dbc i W` (on `d.P`) and `W` (on `(c0.prod d).P`), from `keyMI`, `lerayPushE_nat`
  and `lerayPushEquiv_transport` (σ-square `sig_wg'`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

universe w u

section CoreGen

end CoreGen

variable {Λ : Type u} [CommRing Λ]

section ArCore

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)

/-- **The Frobenius core (E4)**, `Ext` form, in the native spelling of `keyMI` / `lerayPushE_nat` /
`lerayPushEquiv_transport` (every object under `R^q π_*` written explicitly; the `arithE_eq` spelling is
bridged in E5). -/
theorem arithCore {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (i : ℕ) (W : WeilSh Λ (cptIsoBC d0 dd.eX hg).eX)
    (hN : ∀ q : ℕ, q ≠ i → IsZero (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj
      (((c0.prod d).ext Λ).obj W.G)))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj
      ((pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))))
    (m : ℕ) (y : Ext.{u} (unitSh Λ d.P) ((d.ext Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G)) m) :
    haveI : PreservesLimitsOfSize (push (pullback.snd c0.fbar d.fbar) Λ) :=
      (pullAdj (pullback.snd c0.fbar d.fbar) Λ).rightAdjoint_preservesLimits
    haveI : PreservesFiniteLimits (push (pullback.snd c0.fbar d.fbar) Λ) := inferInstance
    ((lerayRowEquiv (pullAdj (pullback.snd c0.fbar d.fbar) Λ) (unitSh Λ d.P) i (((c0.prod d).ext Λ).obj W.G) hN m).trans
        (extIsoLeft (EtMV.pullUnit Λ (pullback.snd c0.fbar d.fbar)) (((c0.prod d).ext Λ).obj W.G) (m + i)))
      ((((Ext.mk₀ (EtMV.pullUnit Λ dd.eP.hom).hom).comp (y.mapExactFunctor (pull dd.eP.hom Λ)) (zero_add m)).comp
        (Ext.mk₀ (CategoryStruct.comp
          (X := (pull dd.eP.hom Λ).obj ((d.ext Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G)))
          (Y := (d.ext Λ).obj ((pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G)))
          (Z := (d.ext Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G))
          ((extTr dd Λ).hom.app (((c0.baseChange g).Rshriek Λ i).obj W.G))
          ((d.ext Λ).map (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G))
            (Y := ((c0.baseChange g).Rshriek Λ i).obj W.G)
            (CategoryStruct.comp (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G))
              (Y := ((c0.baseChange g).Rshriek Λ i).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
              (Z := ((c0.baseChange g).Rshriek Λ i).obj W.G)
              ((cptTr (cptIsoBC d0 dd.eX hg) Λ i).hom.app W.G) (((c0.baseChange g).Rshriek Λ i).map W.φ.hom)))))
          (add_zero m)).comp
        (Ext.mk₀ (keyIso c0 d gZ hP i W.G).inv) (add_zero m)) =
    ((Ext.mk₀ (EtMV.pullUnit Λ (cptIsoProd d0 dd hB).eP.hom).hom).comp
      ((((lerayRowEquiv (pullAdj (pullback.snd c0.fbar d.fbar) Λ) (unitSh Λ d.P) i (((c0.prod d).ext Λ).obj W.G) hN m).trans
        (extIsoLeft (EtMV.pullUnit Λ (pullback.snd c0.fbar d.fbar)) (((c0.prod d).ext Λ).obj W.G) (m + i)))
          (y.comp (Ext.mk₀ (keyIso c0 d gZ hP i W.G).inv) (add_zero m))).mapExactFunctor
        (pull (cptIsoProd d0 dd hB).eP.hom Λ)) (zero_add _)).comp
      (Ext.mk₀ (CategoryStruct.comp (X := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))
        (Y := ((c0.prod d).ext Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
        (Z := ((c0.prod d).ext Λ).obj W.G)
        ((extTr (cptIsoProd d0 dd hB) Λ).hom.app W.G) (((c0.prod d).ext Λ).map W.φ.hom))) (add_zero _) :=
  haveI : PreservesLimitsOfSize (push (pullback.snd c0.fbar d.fbar) Λ) :=
    (pullAdj (pullback.snd c0.fbar d.fbar) Λ).rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits (push (pullback.snd c0.fbar d.fbar) Λ) := inferInstance
  arCoreGen (pull dd.eP.hom Λ) (pull (cptIsoProd d0 dd hB).eP.hom Λ)
    (B := (d.ext Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G))
    (E := (d.ext Λ).obj ((pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G)))
    (M0 := ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived i).obj (((c0.prod d).ext Λ).obj W.G))
    (M := ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived i).obj
      ((pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G)))
    (N0 := ((c0.prod d).ext Λ).obj W.G)
    (EtMV.pullUnit Λ dd.eP.hom).hom (EtMV.pullUnit Λ (cptIsoProd d0 dd hB).eP.hom).hom
    ((extTr dd Λ).hom.app (((c0.baseChange g).Rshriek Λ i).obj W.G))
    ((d.ext Λ).map (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G))
      (Y := ((c0.baseChange g).Rshriek Λ i).obj W.G)
      (CategoryStruct.comp (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ i).obj W.G))
        (Y := ((c0.baseChange g).Rshriek Λ i).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
        (Z := ((c0.baseChange g).Rshriek Λ i).obj W.G)
        ((cptTr (cptIsoBC d0 dd.eX hg) Λ i).hom.app W.G) (((c0.baseChange g).Rshriek Λ i).map W.φ.hom)))
    (keyIso c0 d gZ hP i W.G).inv
    (bcMorSq Λ (cptIsoProd d0 dd hB).eP.hom dd.eP.hom (pullback.snd c0.fbar d.fbar)
      (pullback.snd c0.fbar d.fbar) (sig_wg' c0 d d0 dd hB) i (((c0.prod d).ext Λ).obj W.G))
    (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived i).map
      (X := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))
      (Y := ((c0.prod d).ext Λ).obj W.G)
      (CategoryStruct.comp (X := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))
        (Y := ((c0.prod d).ext Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
        (Z := ((c0.prod d).ext Λ).obj W.G)
        ((extTr (cptIsoProd d0 dd hB) Λ).hom.app W.G) (((c0.prod d).ext Λ).map W.φ.hom)))
    (CategoryStruct.comp (X := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))
        (Y := ((c0.prod d).ext Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
        (Z := ((c0.prod d).ext Λ).obj W.G)
        ((extTr (cptIsoProd d0 dd hB) Λ).hom.app W.G) (((c0.prod d).ext Λ).map W.φ.hom))
    ((lerayRowEquiv (pullAdj (pullback.snd c0.fbar d.fbar) Λ) (unitSh Λ d.P) i (((c0.prod d).ext Λ).obj W.G) hN m).trans
        (extIsoLeft (EtMV.pullUnit Λ (pullback.snd c0.fbar d.fbar)) (((c0.prod d).ext Λ).obj W.G) (m + i)))
    ((lerayRowEquiv (pullAdj (pullback.snd c0.fbar d.fbar) Λ) (unitSh Λ d.P) i
        ((pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G)) hN' m).trans
      (extIsoLeft (EtMV.pullUnit Λ (pullback.snd c0.fbar d.fbar))
        ((pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G)) (m + i)))
    (keyMI c0 d d0 dd hB hg gZ hP i W)
    (lerayPushE_nat (pullback.snd c0.fbar d.fbar)
      (N := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))
      (N' := ((c0.prod d).ext Λ).obj W.G)
      (CategoryStruct.comp (X := (pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G))
        (Y := ((c0.prod d).ext Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
        (Z := ((c0.prod d).ext Λ).obj W.G)
        ((extTr (cptIsoProd d0 dd hB) Λ).hom.app W.G) (((c0.prod d).ext Λ).map W.φ.hom)) i hN' hN m)
    (lerayPushEquiv_transport (cptIsoProd d0 dd hB).eP.hom dd.eP.hom (pullback.snd c0.fbar d.fbar)
      (pullback.snd c0.fbar d.fbar) (sig_wg' c0 d d0 dd hB) (((c0.prod d).ext Λ).obj W.G) i hN hN' m) y

end ArCore

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArHC =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5c): the E5 core square

`hcLerayCoreEw` (the spelling of `hcLerayEquiv`, maps written with `Ew`): the one-row compact Leray map
intertwines `arithE dd (rshriekW dbc i W)` and `arithE dP W`. Proof: the generic function-level square `comm4`,
instantiated with the `Ext`-form lemmas (`arithE_eqT`, `Hiso_eq_compA`, `lerayPushEquiv_applyA`, `arithE_eqV`) and
`arithCore`. File split for the 60 user-s rule: the `⇑` form `hcLerayCore` is in `Def_RP_EtArith_A_ArHCo`.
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

section ArHL

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)

/-- E5 core in the spelling of `hcLerayEquiv` (`prodPr`, `rshriekW`), maps written with `Ew`: `comm4` over the
`Ext`-form lemmas and `arithCore`. The `⇑`-spelled form `hcLerayCore` is in `Def_RP_EtArith_A_ArHCo`. -/
theorem hcLerayCoreEw {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (i : ℕ) (W : WeilSh Λ (cptIsoBC d0 dd.eX hg).eX)
    (hN : ∀ q : ℕ, q ≠ i → IsZero (((push (prodPr c0 d) Λ).rightDerived q).obj
      (((c0.prod d).ext Λ).obj W.G)))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj
      ((pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G)))) (m : ℕ)
    (y : H Λ ((d.ext Λ).obj (rshriekW (cptIsoBC d0 dd.eX hg) i W).G) m)  :
      Ew (lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m)
          (Ew (Hiso Λ (keyIso c0 d gZ hP i W.G).symm m) (Ew (arithE dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m) y)) =
        Ew (arithE (cptIsoProd d0 dd hB) W (m + i))
          (Ew (lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m)
            (Ew (Hiso Λ (keyIso c0 d gZ hP i W.G).symm m) y)) := by
  exact comm4 (fun a => arithE_eqT dd (((c0.baseChange g).Rshriek Λ i).obj W.G)
      (((c0.baseChange g).Rshriek Λ i).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G))
      ((cptTr (cptIsoBC d0 dd.eX hg) Λ i).app W.G) (((c0.baseChange g).Rshriek Λ i).mapIso W.φ) m a)
    (fun a => Hiso_eq_compA (keyIso c0 d gZ hP i W.G).symm m a)
    (fun a => lerayPushEquiv_applyA (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m a)
    (fun a => arithE_eqV (cptIsoProd d0 dd hB) W.G W.φ (m + i)
      (Y := ((c0.prod d).ext Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj W.G)) rfl
      ((extTr (cptIsoProd d0 dd hB) Λ).hom.app W.G) (((c0.prod d).ext Λ).map W.φ.hom) HEq.rfl HEq.rfl a)
    (arithCore c0 d d0 dd hB hg gZ hP i W hN hN' m) y

end ArHL

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArHCo =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5c): the E5 core square, `⇑` spelling

`hcLerayCore`: `hcLerayCoreEw` (file `Def_RP_EtArith_A_ArHC`) with the plain-function wrapper `Ew` unfolded
(definitional). Split from `ArHC` for the 60 user-s rule: each statement pays its own kernel check of the
`Ext`-group instances.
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

section ArHL

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)

/-- E5 core in the spelling of `hcLerayEquiv` (`prodPr`, `rshriekW`): `hcLerayCoreEw` with `Ew` unfolded. -/
theorem hcLerayCore {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (i : ℕ) (W : WeilSh Λ (cptIsoBC d0 dd.eX hg).eX)
    (hN : ∀ q : ℕ, q ≠ i → IsZero (((push (prodPr c0 d) Λ).rightDerived q).obj
      (((c0.prod d).ext Λ).obj W.G)))
    (hN' : ∀ q : ℕ, q ≠ i → IsZero (((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj
      ((pull (cptIsoProd d0 dd hB).eP.hom Λ).obj (((c0.prod d).ext Λ).obj W.G)))) (m : ℕ)
    (y : H Λ ((d.ext Λ).obj (rshriekW (cptIsoBC d0 dd.eX hg) i W).G) m) :
      lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m
          (Hiso Λ (keyIso c0 d gZ hP i W.G).symm m (arithE dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m y)) =
        arithE (cptIsoProd d0 dd hB) W (m + i)
          (lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj W.G) i hN m
            (Hiso Λ (keyIso c0 d gZ hP i W.G).symm m y)) :=
  hcLerayCoreEw c0 d d0 dd hB hg gZ hP i W hN hN' m y

end ArHL

end RamanujanPetersson.EtArithA

end

end


