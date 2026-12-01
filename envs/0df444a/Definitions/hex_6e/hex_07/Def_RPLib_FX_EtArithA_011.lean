-- Prove2me | Definitions.hex_6e.hex_07.Def_RPLib_FX_EtArithA_011
-- name    : RPLib_FX_EtArithA_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:23:41.770455+00:00
-- url     : https://prove2.me/theorems/6e071b1c-b730-5f1e-85e2-803c5aa1ff34
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 011
-- statement:
--   File 011 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_OkFC`: S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in `openKeyIso` / `cptTr` form
--   * `S4.Def_RP_EtArith_A_KnOpB`: S4-EtArith-A, part P5d (2b/3): `knOpNat`
--   * `S4.Def_RP_EtArith_A_KnOp`: S4-EtArith-A, part P5d (2/3): `openKeyIso_natural`
--   * `S4.Def_RP_EtArith_A_ArEG`: S4-EtArith-A, part P5-FROB (step E5b): `arithE` of an explicit Weil sheaf in `Ext` form
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_63.hex_b6.Def_RPLib_FX_EtArithA_008
import Definitions.hex_01.hex_cf.Def_RPLib_FX_EtArithA_009

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 011

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_OkFC`: S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in `openKeyIso` / `cptTr` form
* `S4.Def_RP_EtArith_A_KnOpB`: S4-EtArith-A, part P5d (2b/3): `knOpNat`
* `S4.Def_RP_EtArith_A_KnOp`: S4-EtArith-A, part P5d (2/3): `openKeyIso_natural`
* `S4.Def_RP_EtArith_A_ArEG`: S4-EtArith-A, part P5-FROB (step E5b): `arithE` of an explicit Weil sheaf in `Ext` form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_OkFC =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in `openKeyIso` / `cptTr` form

**`okFaceC`**: `σY^*(openKeyIso F).hom ≫ (cptTr dbc q).hom.app F = sqQ.app ≫ j^*(T_M) ≫ (openKeyIso σX^*F).hom`,
with `T_M` written over `prZ` (the form produced by `closedGen_sigma`). Proof: an HEq chain from `okA_heq`,
`cptTr_bc_heq` and `okFaceC_al`; every congruence argument is `(by exact ..)` (kb addendum s37).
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

section GenH

end GenH

section FaceC

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)
  {sA : pullback c0.fbar (d.i ≫ d.fbar) ⟶ pullback c0.fbar (d.i ≫ d.fbar)}
  (wg : pullback.snd c0.fbar (d.i ≫ d.fbar) ≫ dd.eZ.hom = sA ≫ pullback.snd c0.fbar (d.i ≫ d.fbar))
  (wP : iP c0 d ≫ sA = prSZ c0 d d0 dd hB ≫ iP c0 d)
  (wc : bcSP c0 d0 dd.eX hg ≫ mapJ d c0.fbar = mapJ d c0.fbar ≫ sA)
  (wq : bcSZ c0 d0 dd.eX hg ≫ mapJ d (c0.i ≫ c0.fbar) = mapJ d (c0.i ≫ c0.fbar) ≫ prSZ c0 d d0 dd hB)

include wc wq in
/-- **Face C** in `openKeyIso` / `cptTr` form; `T_M` over `prZ` as in `closedGen_sigma`. -/
theorem okFaceC (q : ℕ) (F : EtSh Λ (pullback f0 g))
    (TP : lsh (prodJ c0 d) Λ ⋙ pull (prSZ c0 d d0 dd hB) Λ ≅
      pull (cptIsoBC d0 dd.eX hg).eX.hom Λ ⋙ lsh (prodJ c0 d) Λ)
    (hTP : TP.inv = lshCell Λ (prodJ c0 d) (prSZ c0 d d0 dd hB) (cptIsoBC d0 dd.eX hg).eX.hom
      (prodJ c0 d) (cptIsoProd d0 dd hB).hj.symm) :
    (pull dd.eX.hom Λ).map (openKeyIso c0 d q F).hom ≫ (cptTr (cptIsoBC d0 dd.eX hg) Λ q).hom.app F =
      (sqQ d.j d.j dd.eZ.hom dd.eX.hom dd.hj.symm).hom.app (midR c0 d q F) ≫
        (pull d.j Λ).map (bcMorSq Λ sA dd.eZ.hom (prZ c0 d) (prZ c0 d) wg q (midSh c0 d F) ≫
          ((push (prZ c0 d) Λ).rightDerived q).map (X := (pull sA Λ).obj (midSh c0 d F))
            (Y := midSh c0 d ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F))
            ((bcCell Λ (prSZ c0 d d0 dd hB) sA (iP c0 d) (iP c0 d) wP).app ((lsh (prodJ c0 d) Λ).obj F) ≫
              (push (iP c0 d) Λ).map (TP.hom.app F) :)) ≫
        (openKeyIso c0 d q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)).hom := by
  obtain ⟨T, hT⟩ : ∃ T : lsh (bcJ c0 (g := g)) Λ ⋙ pull (bcSZ c0 d0 dd.eX hg) Λ ≅
      pull (cptIsoBC d0 dd.eX hg).eX.hom Λ ⋙ lsh (bcJ c0 (g := g)) Λ,
      T = trJ Λ (cptIsoBC d0 dd.eX hg) := ⟨_, rfl⟩
  have hT' : T.inv = lshCell Λ (bcJ c0 (g := g)) (bcSZ c0 d0 dd.eX hg) (cptIsoBC d0 dd.eX hg).eX.hom
      (bcJ c0 (g := g)) (cptIsoBC d0 dd.eX hg).hj.symm := by
    subst hT; exact trJ_inv_eq _
  have e1 := okA_heq (Λ := Λ) c0 d q F
  have e2 := cptTr_bc_heq c0 d0 dd.eX hg q F T hT
  have e3 := okA_heq (Λ := Λ) c0 d q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)
  have e4 := okFaceC_al c0 d d0 dd hB hg wg wP wc wq q F T hT' TP hTP
  refine eq_of_heq (((comp_heq_gen _ _ _ _ (by exact rfl) (by exact rfl) (by exact rfl)
    (map_heq_gen2 (pull dd.eX.hom Λ) (pull dd.eX.hom Λ) (by exact rfl) _ _ (by exact rfl) (by exact rfl) e1)
    e2).trans (heq_of_eq e4)).trans ?_)
  exact comp_heq_gen _ _ _ _ (by exact rfl) (by exact rfl) (by exact rfl)
    (app_heq_gen _ _ (by exact rfl) (by exact rfl) (by exact HEq.rfl) (by exact rfl))
    (comp_heq_gen _ _ _ _ (by exact rfl) (by exact rfl) (by exact rfl)
      (map_heq_gen2 (pull d.j Λ) (pull d.j Λ) (by exact rfl) _ _ (by exact rfl) (by exact rfl)
        (by exact comp_heq_gen _ _ _ _ (by exact rfl) (by exact rfl) (by exact rfl)
                (by exact bcMorSq_heq_h _ _ _ _ (by exact rfl) (by exact rfl) _ _)
                (map_heq_gen2 _ _ (by exact rfl) _ _ (by exact rfl) (by exact rfl) (by exact HEq.rfl))))
      e3.symm)

end FaceC

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KnOpB =====
section

/-!
# S4-EtArith-A, part P5d (2b/3): `knOpNat`

`knOpO_eq` (`openKeyIso_hom_eq` in the binder spelling) and `knOpNat`: `openNat_gen'` applied to the aligned data
`knOpTh`, `knOpTh_nat`, `bcCell`, `lshCell`, `pullLshSq` (`pullLshSq_inv_eq`), `pullIdIso`, `knOpO`, `knOpO_eq`.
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

section KnOpB

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

theorem knOpO_eq (q : ℕ) (F : EtSh Λ (pullback f0 g)) : knOpO c0 d q F = knOpTh c0 d q ((push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)) ≫
    ((push (pullback.snd c0.fbar g) Λ).rightDerived q).map ((bcCell Λ (mapJ d (c0.i ≫ c0.fbar)) (mapJ d c0.fbar) (iP c0 d) (bcI c0 (g := g)) (lsqZ c0 d).w.symm).app ((lsh (prodJ c0 d) Λ).obj F) ≫ (push (bcI c0 (g := g)) Λ).map ((pullLshSq (lsqX c0 d) F).hom ≫ (lsh (bcJ c0 (g := g)) Λ).map ((pullIdIso Λ _).hom.app F))) :=
  openKeyIso_hom_eq c0 d q F

/-- Naturality of `knOpO` (`openNat_gen'` with aligned data). -/
theorem knOpNat (q : ℕ) {F F' : EtSh Λ (pullback f0 g)} (a : F ⟶ F') :
    (pull d.j Λ).map (((push (prZ c0 d) Λ).rightDerived q).map ((push (iP c0 d) Λ).map ((lsh (prodJ c0 d) Λ).map a))) ≫ knOpO c0 d q F' = knOpO c0 d q F ≫ (((lsh (bcJ c0 (g := g)) Λ) ⋙ (push (bcI c0 (g := g)) Λ)) ⋙ ((push (pullback.snd c0.fbar g) Λ).rightDerived q)).map a :=
  openNat_gen' (lsh (prodJ c0 d) Λ) (push (iP c0 d) Λ) ((push (prZ c0 d) Λ).rightDerived q) (pull d.j Λ) (pull (mapJ d c0.fbar) Λ) ((push (pullback.snd c0.fbar g) Λ).rightDerived q) (pull (mapJ d (c0.i ≫ c0.fbar)) Λ) (push (bcI c0 (g := g)) Λ) (pull (𝟙 _) Λ) (lsh (bcJ c0 (g := g)) Λ) (knOpTh c0 d q) (fun φ => knOpTh_nat c0 d q φ)
    (bcCell Λ (mapJ d (c0.i ≫ c0.fbar)) (mapJ d c0.fbar) (iP c0 d) (bcI c0 (g := g)) (lsqZ c0 d).w.symm) (lshCell Λ (prodJ c0 d) (mapJ d (c0.i ≫ c0.fbar)) (𝟙 _) (bcJ c0 (g := g)) (lsqX c0 d).w) (fun F => pullLshSq (lsqX c0 d) F) (fun F => pullLshSq_inv_eq (lsqX c0 d) F) (pullIdIso Λ _).hom
    (knOpO c0 d q) (knOpO_eq c0 d q) a

end KnOpB

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KnOp =====
section

/-!
# S4-EtArith-A, part P5d (2/3): `openKeyIso_natural`

`d.j^*(M_q a) ≫ openKeyIso F' = openKeyIso F ≫ R^q f_!(a)`: `knOpNat` (files `KnOpA`, `KnOpB`: `openKeyIso_hom_eq` +
`openNat_gen'` with `bcMorSq_natural`, `bcCell`, `lshCell` (`pullLshSq_inv_eq`) and `pullIdIso` naturality),
restated in the original spelling.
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

section KnOp

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- `openKeyIso` is natural in `F`. -/
theorem openKeyIso_natural (q : ℕ) {F F' : EtSh Λ (pullback f0 g)} (a : F ⟶ F') :
    (pull d.j Λ).map (((push (prZ c0 d) Λ).rightDerived q).map ((push (iP c0 d) Λ).map ((lsh (prodJ c0 d) Λ).map a))) ≫
        (openKeyIso c0 d q F').hom =
      (openKeyIso c0 d q F).hom ≫ ((c0.baseChange g).Rshriek Λ q).map a :=
  knOpNat c0 d q a

end KnOp

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArEG =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5b): `arithE` of an explicit Weil sheaf in `Ext` form

`arithE_eqG`: the generic form spelled through `G` and `φ` only (term: `arithE_eq` at `WeilSh.mk G φ`; the kernel
compares arguments at regular heads, see the unit NOTES, kernel rule s42). `arithE_eqV`/`arithE_eqT` are in
`Def_RP_EtArith_A_ArEV` (file split for the 60 user-s rule).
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

/-- `arithE` of an explicit Weil sheaf `⟨G, φ⟩` in `Ext` form, spelled through `G` and `φ` only. -/
theorem arithE_eqG (G : EtSh Λ X) (φ : (pull d.eX.hom Λ).obj G ≅ G) (n : ℕ)
    (y : Ext.{u} (unitSh Λ c.P) ((c.ext Λ).obj G) n) :
    arithE d (WeilSh.mk (Λ := Λ) (σ := d.eX) G φ) n y =
      ((Ext.mk₀ (EtMV.pullUnit Λ d.eP.hom).hom).comp (y.mapExactFunctor (pull d.eP.hom Λ)) (zero_add n)).comp
        (Ext.mk₀ ((extTrApp d Λ G).hom ≫ (c.ext Λ).map φ.hom)) (add_zero n) :=
  arithE_eq d (WeilSh.mk (Λ := Λ) (σ := d.eX) G φ) n y

end G

end RamanujanPetersson.EtArithA

end

end


