-- Prove2me | Definitions.hex_01.hex_cf.Def_RPLib_FX_EtArithA_009
-- name    : RPLib_FX_EtArithA_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:18:00.641806+00:00
-- url     : https://prove2.me/theorems/01cfbba6-c53d-5076-9582-f50b566bce9b
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 009
-- statement:
--   File 009 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_KsSq`: S4-EtArith-A, part KEY-SIGMA: the closed square of the `keyIso` σ-square (concrete)
--   * `S4.Def_RP_EtArith_A_ArithBdA`: S4-EtArith-A, part 14a (row P15-FROB): boundary classes under pull-back, `arithE` in `Ext` form
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_0e.hex_11.Def_RPLib_FX_EtArithA_005
import Definitions.hex_e9.hex_27.Def_RPLib_FX_EtArithA_007

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 009

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_KsSq`: S4-EtArith-A, part KEY-SIGMA: the closed square of the `keyIso` σ-square (concrete)
* `S4.Def_RP_EtArith_A_ArithBdA`: S4-EtArith-A, part 14a (row P15-FROB): boundary classes under pull-back, `arithE` in `Ext` form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_KsSq =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: the closed square of the `keyIso` σ-square (concrete)

**`keyClosed`**: `eP^*(closedKeyIso F) ≫ bcCell.app (midR F) ≫ i_*(T_M) =
bcMorSq' ≫ R'.map (bcCell'.app N0 ≫ prodI_*(TP.hom.app F)) ≫ closedKeyIso (σX^*F)` (`T_M` with `midSh`
unfolded: kernel 21.5 -> 14.8 s), from `closedGen_sigma` at
`N0 = prodJ_! F`, `closedGen_natural` along `TP.hom.app F` and `closedKeyIso_eq`, pasted by `closedPaste`.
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

section Closed

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)
  {sA : pullback c0.fbar (d.i ≫ d.fbar) ⟶ pullback c0.fbar (d.i ≫ d.fbar)}
  {sAp : pullback c0.fbar d.fbar ⟶ pullback c0.fbar d.fbar}
  (wg : pullback.snd c0.fbar (d.i ≫ d.fbar) ≫ dd.eZ.hom = sA ≫ pullback.snd c0.fbar (d.i ≫ d.fbar))
  (wP : iP c0 d ≫ sA = prSZ c0 d d0 dd hB ≫ iP c0 d)
  (wpi : prodI c0 d ≫ sAp = prSZ c0 d d0 dd hB ≫ prodI c0 d)
  (wι : iD c0 d ≫ sAp = sA ≫ iD c0 d)
  (wg' : pullback.snd c0.fbar d.fbar ≫ dd.eP.hom = sAp ≫ pullback.snd c0.fbar d.fbar)

include wι in
/-- **Closed square** of the `keyIso` σ-square (`T_M` with `midSh` unfolded; `tM_eq` bridges). -/
theorem keyClosed (q : ℕ) (F : EtSh Λ (pullback f0 g))
    (TP : lsh (prodJ c0 d) Λ ⋙ pull (prSZ c0 d d0 dd hB) Λ ≅
      pull (cptIsoBC d0 dd.eX hg).eX.hom Λ ⋙ lsh (prodJ c0 d) Λ) :
    (pull dd.eP.hom Λ).map (closedKeyIso c0 d q F).hom ≫
        (bcCell Λ dd.eZ.hom dd.eP.hom d.i d.i dd.hi).app (midR c0 d q F) ≫
        (push d.i Λ).map (bcMorSq Λ sA dd.eZ.hom (prZ c0 d) (prZ c0 d) wg q ((push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)) ≫
          ((push (prZ c0 d) Λ).rightDerived q).map (X := (pull sA Λ).obj ((push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)))
            (Y := (push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))
            ((bcCell Λ (prSZ c0 d d0 dd hB) sA (iP c0 d) (iP c0 d) wP).app ((lsh (prodJ c0 d) Λ).obj F) ≫
              (push (iP c0 d) Λ).map (TP.hom.app F) :)) =
      bcMorSq Λ sAp dd.eP.hom (pullback.snd c0.fbar d.fbar) (pullback.snd c0.fbar d.fbar) wg' q
          ((push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)) ≫
        ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).map
          (X := (pull sAp Λ).obj ((push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)))
          (Y := (push (prodI c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)))
          ((bcCell Λ (prSZ c0 d d0 dd hB) sAp (prodI c0 d) (prodI c0 d) wpi).app ((lsh (prodJ c0 d) Λ).obj F) ≫
            (push (prodI c0 d) Λ).map (TP.hom.app F) :) ≫
        (closedKeyIso c0 d q ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)).hom := by
  have h1 := closedGen_sigma (Λ := Λ) (iP c0 d) (iD c0 d) (prodI c0 d) (iP_comp c0 d) (pullback.snd c0.fbar d.fbar) (prZ c0 d) d.i (iD_snd c0 d) (iP c0 d) (iD c0 d) (prodI c0 d) (iP_comp c0 d) (pullback.snd c0.fbar d.fbar) (prZ c0 d) d.i (iD_snd c0 d)
    (prSZ c0 d d0 dd hB) sA sAp dd.eZ.hom dd.eP.hom wP wpi wι wg' wg dd.hi q ((lsh (prodJ c0 d) Λ).obj F)
  have h2 := closedGen_natural (Λ := Λ) (iP c0 d) (iD c0 d) (prodI c0 d) (iP_comp c0 d) (pullback.snd c0.fbar d.fbar) (prZ c0 d) d.i (iD_snd c0 d) q
    (N0 := (pull (prSZ c0 d d0 dd hB) Λ).obj ((lsh (prodJ c0 d) Λ).obj F)) (N0' := (lsh (prodJ c0 d) Λ).obj ((pull (cptIsoBC d0 dd.eX hg).eX.hom Λ).obj F)) (TP.hom.app F)
  have hb : (bcCell Λ dd.eZ.hom dd.eP.hom d.i d.i dd.hi).app
      (((push (prZ c0 d) Λ).rightDerived q).obj ((push (iP c0 d) Λ).obj ((lsh (prodJ c0 d) Λ).obj F))) =
      (bcCell Λ dd.eZ.hom dd.eP.hom d.i d.i dd.hi).app (midR c0 d q F) :=
    eq_of_heq (app_heq_gen _ _ (by exact rfl) (by exact rfl) (by exact HEq.rfl) (by exact rfl))
  rw [hb, ← closedKeyIso_eq] at h1
  rw [← closedKeyIso_eq] at h2
  exact closedPaste (push d.i Λ) ((push (prZ c0 d) Λ).rightDerived q)
    ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q) _ _ _ _ _ _ _ _ _ _ h1 h2

end Closed

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArithBdA =====
section

/-!
# S4-EtArith-A, part 14a (row P15-FROB): boundary classes under pull-back, `arithE` in `Ext` form

* `twist_core`, `extPull_comp_extClass` (generic): pulling back `y ∘ δ_S` along an exact functor `L` and
  twisting by a map of short exact sequences `τ : L S ⟶ S` gives `(pulled y twisted by τ₃) ∘ δ_S`;
* `arithE_eq`: `arithE d A n y = u ∘ L(y) ∘ τ_A` in `Ext` form.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV

universe w u

section Gen

end Gen

variable {Λ : Type u} [CommRing Λ]

section Arith

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- `arithE` in `Ext` form. -/
theorem arithE_eq (A : WeilSh Λ d.eX) (n : ℕ) (y : H Λ ((c.ext Λ).obj A.G) n) :
    arithE d A n y = ((Ext.mk₀ (pullUnit Λ d.eP.hom).hom).comp (y.mapExactFunctor (pull d.eP.hom Λ))
      (zero_add n)).comp (Ext.mk₀ ((extTrApp d Λ A.G).hom ≫ (c.ext Λ).map A.φ.hom)) (add_zero n) := by
  show Hiso Λ ((c.ext Λ).mapIso A.φ) n (trE d A.G n y) = _
  rw [Hiso_eq_Hmap, Hmap_apply, trE, AddEquiv.trans_apply, Hiso_eq_Hmap, Hmap_apply,
    extPullEquiv_apply, ext_comp_mk₀_comp_mk₀]
  rfl

end Arith

end RamanujanPetersson.EtArithA

end

end


