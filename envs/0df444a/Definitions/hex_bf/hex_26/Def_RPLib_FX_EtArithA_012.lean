-- Prove2me | Definitions.hex_bf.hex_26.Def_RPLib_FX_EtArithA_012
-- name    : RPLib_FX_EtArithA_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:52:58.900304+00:00
-- url     : https://prove2.me/theorems/bf264761-4ed7-5fe7-8d3e-052ccd1d55d5
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 012
-- statement:
--   File 012 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_InFC`: S4-EtArith-A, part KEY-SIGMA: the inner face of the `keyIso` σ-square (concrete)
--   * `S4.Def_RP_EtArith_A_KsSig`: S4-EtArith-A, part KEY-SIGMA: the σ-square of `keyIso`
--   * `S4.Def_RP_EtArith_A_KnNat`: S4-EtArith-A, part P5d (3/3): `keyIso` is natural in `F`
--   * `S4.Def_RP_EtArith_A_ArEV`: S4-EtArith-A, part P5-FROB (step E5b'): right- and left-hand `Ext` forms of `arithE`
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_70.hex_c7.Def_RPLib_FX_EtArithA_010
import Definitions.hex_6e.hex_07.Def_RPLib_FX_EtArithA_011

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 012

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_InFC`: S4-EtArith-A, part KEY-SIGMA: the inner face of the `keyIso` σ-square (concrete)
* `S4.Def_RP_EtArith_A_KsSig`: S4-EtArith-A, part KEY-SIGMA: the σ-square of `keyIso`
* `S4.Def_RP_EtArith_A_KnNat`: S4-EtArith-A, part P5d (3/3): `keyIso` is natural in `F`
* `S4.Def_RP_EtArith_A_ArEV`: S4-EtArith-A, part P5-FROB (step E5b'): right- and left-hand `Ext` forms of `arithE`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_InFC =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: the inner face of the `keyIso` σ-square (concrete)

**`keyInner`**: `eZ^*(ε⁻¹ ≫ j_!(pullIsoRes⁻¹ ≫ openKeyIso F)) ≫ trJ.app ≫ j_!(cptTr.app F) = T_M ≫ (same at σX^*F)`,
`innerFace_gen` at `lshAdj d.j`, `lshPullAdj d.j`, `pullIsoRes d.j`, `trJ dd`, `sqQ`, fed with `trJ_counit` and
`okFaceC`.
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

section FaceC

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)
  {sA : pullback c0.fbar (d.i ≫ d.fbar) ⟶ pullback c0.fbar (d.i ≫ d.fbar)}
  (wg : pullback.snd c0.fbar (d.i ≫ d.fbar) ≫ dd.eZ.hom = sA ≫ pullback.snd c0.fbar (d.i ≫ d.fbar))
  (wP : iP c0 d ≫ sA = prSZ c0 d d0 dd hB ≫ iP c0 d)
  (wc : bcSP c0 d0 dd.eX hg ≫ mapJ d c0.fbar = mapJ d c0.fbar ≫ sA)
  (wq : bcSZ c0 d0 dd.eX hg ≫ mapJ d (c0.i ≫ c0.fbar) = mapJ d (c0.i ≫ c0.fbar) ≫ prSZ c0 d d0 dd hB)

include wc wq in
/-- **Inner face** of the `keyIso` σ-square: the `ε⁻¹ ≫ j_!(..)` piece is σ-equivariant with `T_M` over `prZ`. -/
theorem keyInner (q : ℕ) (F : EtSh Λ (pullback f0 g))
    [IsIso ((lshAdj d.j Λ).counit.app (midR c0 d q F))]
    [IsIso ((lshAdj d.j Λ).counit.app (midR c0 d q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))]
    (TP : lsh (prodJ c0 d) Λ ⋙ pull (prSZ c0 d d0 dd hB) Λ ≅
      pull (cptIsoBC d0 dd.eX hg).eX.hom Λ ⋙ lsh (prodJ c0 d) Λ)
    (hTP : TP.inv = lshCell Λ (prodJ c0 d) (prSZ c0 d d0 dd hB) (cptIsoBC d0 dd.eX hg).eX.hom
      (prodJ c0 d) (cptIsoProd d0 dd hB).hj.symm) :
    (pull dd.eZ.hom Λ).map ((asIso ((lshAdj d.j Λ).counit.app (midR c0 d q F))).symm ≪≫
        (lsh d.j Λ).mapIso (((pullIsoRes d.j Λ).app (midR c0 d q F)).symm ≪≫ openKeyIso c0 d q F)).hom ≫
      (trJ Λ dd).hom.app (((c0.baseChange g).Rshriek Λ q).obj F) ≫
        (lsh d.j Λ).map (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ q).obj F)) (Y := ((c0.baseChange g).Rshriek Λ q).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
          ((cptTr (cptIsoBC d0 dd.eX hg) Λ q).hom.app F) =
      CategoryStruct.comp (X := (pull dd.eZ.hom Λ).obj (midR c0 d q F)) (Y := midR c0 d q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
        (bcMorSq Λ sA dd.eZ.hom (prZ c0 d) (prZ c0 d) wg q (midSh c0 d F) ≫
          ((push (prZ c0 d) Λ).rightDerived q).map (X := (pull sA Λ).obj (midSh c0 d F))
            (Y := midSh c0 d ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
            ((bcCell Λ (prSZ c0 d d0 dd hB) sA (iP c0 d) (iP c0 d) wP).app ((lsh (prodJ c0 d) Λ).obj F) ≫
              (push (iP c0 d) Λ).map (TP.hom.app F) :))
        ((asIso ((lshAdj d.j Λ).counit.app (midR c0 d q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))).symm ≪≫
          (lsh d.j Λ).mapIso (((pullIsoRes d.j Λ).app (midR c0 d q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))).symm ≪≫
            openKeyIso c0 d q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))).hom :=
  innerFace_gen (lshAdj d.j Λ) (lshPullAdj d.j Λ) (pullIsoRes d.j Λ) (lshPullAdj_counit_app d.j)
    (pull dd.eZ.hom Λ) (pull dd.eX.hom Λ) (trJ Λ dd) (sqQ d.j d.j dd.eZ.hom dd.eX.hom dd.hj.symm)
    (trJ_counit dd (midR c0 d q F)) (openKeyIso c0 d q F) (openKeyIso c0 d q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
    ((cptTr (cptIsoBC d0 dd.eX hg) Λ q).hom.app F) _
    (okFaceC c0 d d0 dd hB hg wg wP wc wq q F TP hTP)

end FaceC

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KsSig =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: the σ-square of `keyIso`

* `keyAsm_gen2`: `keyAsm_gen` with `v = v1 ≫ v2` (right-associated);
* `tM_eq`: the two spellings of `T_M` agree (congruence, cheap kernel);
* `keyIso_eq'`: `keyIso` as `closedKeyIso ≪≫ i_*(ε⁻¹ ≪≫ j_!(pullIsoRes⁻¹ ≪≫ openKeyIso))` (`rfl`, any instance);
* **`keySigma`**: `eP^*(keyIso F) ≫ bcCell.app (j_! RSh F) ≫ i_*(trJ.app ≫ j_!(cptTr.app F)) =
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

section KeySig

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)
  {sA : pullback c0.fbar (d.i ≫ d.fbar) ⟶ pullback c0.fbar (d.i ≫ d.fbar)}
  {sAp : pullback c0.fbar d.fbar ⟶ pullback c0.fbar d.fbar}
  (wg : pullback.snd c0.fbar (d.i ≫ d.fbar) ≫ dd.eZ.hom = sA ≫ pullback.snd c0.fbar (d.i ≫ d.fbar))
  (wP : iP c0 d ≫ sA = prSZ c0 d d0 dd hB ≫ iP c0 d)
  (wc : bcSP c0 d0 dd.eX hg ≫ mapJ d c0.fbar = mapJ d c0.fbar ≫ sA)
  (wq : bcSZ c0 d0 dd.eX hg ≫ mapJ d (c0.i ≫ c0.fbar) = mapJ d (c0.i ≫ c0.fbar) ≫ prSZ c0 d d0 dd hB)
  (wpi : prodI c0 d ≫ sAp = prSZ c0 d d0 dd hB ≫ prodI c0 d)
  (wι : iD c0 d ≫ sAp = sA ≫ iD c0 d)
  (wg' : pullback.snd c0.fbar d.fbar ≫ dd.eP.hom = sAp ≫ pullback.snd c0.fbar d.fbar)

include wg wP wc wq wι in
/-- **KEY-SIGMA**: the σ-square of `keyIso` (σ-data `sA`, `sAp` and their squares as hypotheses). -/
theorem keySigma {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x)) (q : ℕ) (F : EtSh Λ (pullback f0 g))
    (TP : lsh (prodJ c0 d) Λ ⋙ pull (prSZ c0 d d0 dd hB) Λ ≅
      pull (cptIsoBC d0 dd.eX hg).eX.hom Λ ⋙ lsh (prodJ c0 d) Λ)
    (hTP : TP.inv = lshCell Λ (prodJ c0 d) (prSZ c0 d d0 dd hB) (cptIsoBC d0 dd.eX hg).eX.hom
      (prodJ c0 d) (cptIsoProd d0 dd hB).hj.symm) :
    (pull dd.eP.hom Λ).map (keyIso c0 d gZ hP q F).hom ≫
        (bcCell Λ dd.eZ.hom dd.eP.hom d.i d.i dd.hi).app ((lsh d.j Λ).obj (((c0.baseChange g).Rshriek Λ q).obj F)) ≫
        (push d.i Λ).map ((trJ Λ dd).hom.app (((c0.baseChange g).Rshriek Λ q).obj F) ≫
          (lsh d.j Λ).map (X := (pull dd.eX.hom Λ).obj (((c0.baseChange g).Rshriek Λ q).obj F)) (Y := ((c0.baseChange g).Rshriek Λ q).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
            ((cptTr (cptIsoBC d0 dd.eX hg) Λ q).hom.app F)) =
      bcMorSq Λ sAp dd.eP.hom (pullback.snd c0.fbar d.fbar) (pullback.snd c0.fbar d.fbar) wg' q
          ((push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)) ≫
        ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).map
          (X := (pull sAp Λ).obj ((push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)))
          (Y := (push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))
          ((bcCell Λ (prSZ c0 d d0 dd hB) sAp (prodI c0 d) (prodI c0 d) wpi).app ((lsh (prodJ c0 d) Λ).obj F) ≫
            (push (prodI c0 d) Λ).map (TP.hom.app F) :) ≫
        (keyIso c0 d gZ hP q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)).hom := by
  have := isIso_counit_midR c0 d gZ hP q F
  have := isIso_counit_midR c0 d gZ hP q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)
  have hIn := keyInner c0 d d0 dd hB hg wg wP wc wq q F TP hTP
  rw [tM_eq c0 d d0 dd hB hg wg wP q F TP] at hIn
  rw [keyIso_eq' c0 d gZ hP q F, keyIso_eq' c0 d gZ hP q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)]
  exact keyAsm_gen2 (pull dd.eP.hom Λ) (push d.i Λ) (pull dd.eZ.hom Λ)
    (bcCell Λ dd.eZ.hom dd.eP.hom d.i d.i dd.hi) _ _ _ _ _ _ _ _
    hIn
    (keyClosed c0 d d0 dd hB hg wg wP wpi wι wg' q F TP)

end KeySig

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KnNat =====
section

/-!
# S4-EtArith-A, part P5d (3/3): `keyIso` is natural in `F`

**`keyIso_natural`**: `keyIso F ≫ d.ext(R^q f_! a) = R^q π_*(prod.ext a) ≫ keyIso F'` (`keyNat_gen'`),
where `M_q a = R^q prZ_*(iP_*(prodJ_! a))`.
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

section KnNat

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **`keyIso` is natural in `F`** (P5d). -/
theorem keyIso_natural {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (q : ℕ) {F F' : EtSh Λ (pullback f0 g)} (a : F ⟶ F') :
    (keyIso c0 d gZ hP q F).hom ≫ (d.ext Λ).map (((c0.baseChange g).Rshriek Λ q).map a) =
      ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).map (((c0.prod d).ext Λ).map a) ≫
        (keyIso c0 d gZ hP q F').hom :=
  have := isIso_counit_midR c0 d gZ hP q F
  have := isIso_counit_midR c0 d gZ hP q F'
  keyNat_gen' (push d.i Λ) (lsh d.j Λ) (res d.j Λ) (pull d.j Λ) (lshAdj d.j Λ).counit (pullIsoRes d.j Λ)
    _ _ _ _ _ (closedKeyIso_natural c0 d q a) _ _ (openKeyIso_natural c0 d q a) _ _
    (keyIso_eq' c0 d gZ hP q F) (keyIso_eq' c0 d gZ hP q F')

end KnNat

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArEV =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5b'): right- and left-hand `Ext` forms of `arithE`

`arithE_eqV` (middle object and factors supplied by the caller) and `arithE_eqT` (Frobenius structure a composite
`α ≪≫ β`), both from `arithE_eqG`.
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

section G

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- Right-hand form: the middle object `Y` and both factors are supplied by the caller (spelled freely). -/
theorem arithE_eqV (G : EtSh Λ X) (φ : (pull d.eX.hom Λ).obj G ≅ G) (n : ℕ) {Y : EtSh Λ c.P}
    (hY : Y = (c.ext Λ).obj ((pull d.eX.hom Λ).obj G))
    (f' : (pull d.eP.hom Λ).obj ((c.ext Λ).obj G) ⟶ Y) (g' : Y ⟶ (c.ext Λ).obj G)
    (hf : HEq f' ((extTr d Λ).hom.app G)) (hg : HEq g' ((c.ext Λ).map φ.hom))
    (y : Ext.{u} (unitSh Λ c.P) ((c.ext Λ).obj G) n) :
    arithE d (WeilSh.mk (Λ := Λ) (σ := d.eX) G φ) n y =
      ((Ext.mk₀ (EtMV.pullUnit Λ d.eP.hom).hom).comp (y.mapExactFunctor (pull d.eP.hom Λ)) (zero_add n)).comp
        (Ext.mk₀ (CategoryStruct.comp (X := (pull d.eP.hom Λ).obj ((c.ext Λ).obj G)) (Y := Y)
          (Z := (c.ext Λ).obj G) f' g')) (add_zero n) := by
  subst hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [arithE_eqG, extTrApp, Iso.app_hom]

/-- Left-hand form: the Frobenius structure is a composite `α ≪≫ β` through a given middle object `G1`. -/
theorem arithE_eqT (G G1 : EtSh Λ X) (α : (pull d.eX.hom Λ).obj G ≅ G1) (β : G1 ≅ G) (n : ℕ)
    (y : Ext.{u} (unitSh Λ c.P) ((c.ext Λ).obj G) n) :
    arithE d (WeilSh.mk (Λ := Λ) (σ := d.eX) G
        (Iso.trans (X := (pull d.eX.hom Λ).obj G) (Y := G1) (Z := G) α β)) n y =
      ((Ext.mk₀ (EtMV.pullUnit Λ d.eP.hom).hom).comp (y.mapExactFunctor (pull d.eP.hom Λ)) (zero_add n)).comp
        (Ext.mk₀ (CategoryStruct.comp (X := (pull d.eP.hom Λ).obj ((c.ext Λ).obj G))
          (Y := (c.ext Λ).obj ((pull d.eX.hom Λ).obj G)) (Z := (c.ext Λ).obj G) ((extTr d Λ).hom.app G)
          ((c.ext Λ).map (X := (pull d.eX.hom Λ).obj G) (Y := G)
            (CategoryStruct.comp (X := (pull d.eX.hom Λ).obj G) (Y := G1) (Z := G) α.hom β.hom))))
        (add_zero n) := by
  rw [arithE_eqG, extTrApp, Iso.app_hom, Iso.trans_hom]

end G

end RamanujanPetersson.EtArithA

end

end


