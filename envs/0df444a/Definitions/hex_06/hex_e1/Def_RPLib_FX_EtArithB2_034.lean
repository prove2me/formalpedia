-- Prove2me | Definitions.hex_06.hex_e1.Def_RPLib_FX_EtArithB2_034
-- name    : RPLib_FX_EtArithB2_034
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:06:04.035187+00:00
-- url     : https://prove2.me/theorems/06e1c46a-91f6-5d7f-9a21-ee878d38c878
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 034
-- statement:
--   File 034 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResFibAr`: S4-EtArith-B2 (11) R5-B B4c: the orbit transport and the fibre Frobenius commute with `resH`
--   * `S4.Def_RP_EtArith_B2_ResFibArN2`: S4-EtArith-B2 (9b) R5b: the fibre Frobenius `fibArith` is natural in Weil maps
--   * `S4.Def_RP_EtArith_P_P4Ar`: S4-EtArith-P, part Pa8c (row P4-ARITH, iterate form): the arithmetic Frobenius under proper base change
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_d6.hex_28.Def_RPLib_FX_EtArithB2_031
import Definitions.hex_5f.hex_cc.Def_RPLib_FX_EtArithB2_032
import Definitions.hex_eb.hex_6b.Def_RPLib_FX_EtArithB2_033

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 034

Declarations of the formalization of restriction of scalars resSc along a ring map Λ' → Λ for étale
sheaves (compatibility with pull, push, j_!, i_* j_!, tensor products and Weil structures; the induced map
resH on Ext), the level map lvl : (R^q f_! K')_s → (R^q f_! K)_s along a reduction map K' → resSc K at a
geometric point (via proper base change), its surjectivity (lvl_surjective_of_stalk), its bijectivity after
Λ ⊗_Λ' - (lvl_tens_bijective) and its compatibility with the arithmetic Frobenius (lvl_arith), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B2_ResFibAr`: S4-EtArith-B2 (11) R5-B B4c: the orbit transport and the fibre Frobenius commute with `resH`
* `S4.Def_RP_EtArith_B2_ResFibArN2`: S4-EtArith-B2 (9b) R5b: the fibre Frobenius `fibArith` is natural in Weil maps
* `S4.Def_RP_EtArith_P_P4Ar`: S4-EtArith-P, part Pa8c (row P4-ARITH, iterate form): the arithmetic Frobenius under proper base change
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResFibAr =====
section

/-!
# S4-EtArith-B2 (11) R5-B B4c: the orbit transport and the fibre Frobenius commute with `resH`

**`fibOrb_res`** (induction on the orbit length, from `fibT_res`), `fibEqH_res` and **`fibArith_res`**, in
`Ewa`/`Ewr` form (kernel-cheap).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

section P4

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)
variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c)

/-- **The fibre Frobenius `fibArith` commutes with `resH`.** -/
theorem fibArith_res (W : WeilSh Λ d.eX) (q r : ℕ) (s : Spec (CommRingCat.of K) ⟶ B)
    (h : IsPtOver (sigK τ) d.eB r s)
    (x : H Λ (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q) :
    Ewa (fibArith τ d (resW φ W) q r s h)
        (Ewa (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G).symm q) (Ewr (resH φ _ _ q) x)) =
      Ewa (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G).symm q)
        (Ewr (resH φ _ _ q) (Ewa (fibArith τ d W q r s h) x)) := by
  rw [fibArith, fibArith]
  erw [transH_apply, transH_apply]
  rw [fibOrb_res φ τ d W q r s x]
  exact fibEqH_res φ d W q _ _

end P4

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibArN2 =====
section

/-!
# S4-EtArith-B2 (9b) R5b: the fibre Frobenius `fibArith` is natural in Weil maps

`fibEqH_natural` and **`fibArith_natural`**: for a map of Weil sheaves `a : W ⟶ W'`, `fibArith W'` and `fibArith W`
(S4-EtArith-P) commute with `Hmap` of `ext_s ((pull ι_s).map a)` (`fibOrb_natural` is in `ResFibArN`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}}
  {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- **The fibre Frobenius `fibArith` is natural in Weil maps.** -/
theorem fibArith_natural {W W' : WeilSh Λ d.eX} (a : WeilHom Λ W W') (q r : ℕ)
    (s : Spec (CommRingCat.of K) ⟶ B) (h : IsPtOver (sigK τ) d.eB r s)
    (x : H Λ (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q) :
    Ewa (fibArith τ d W' q r s h) (Hmap Λ (((fibCpt c (kPt s)).ext Λ).map ((pull (cptιX c (kPt s)) Λ).map a.a)) q x) =
      Hmap Λ (((fibCpt c (kPt s)).ext Λ).map ((pull (cptιX c (kPt s)) Λ).map a.a)) q
        (Ewa (fibArith τ d W q r s h) x) := by
  rw [fibArith, fibArith, transH_apply, transH_apply, fibOrb_natural, fibEqH_natural]

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_P_P4Ar =====
section

/-!
# S4-EtArith-P, part Pa8c (row P4-ARITH, iterate form): the arithmetic Frobenius under proper base change

**`pbcEquivC_arithPt`** (P4, iterate form): under `pbcEquivC` at `s`, the arithmetic stalk Frobenius `arithPt` of
`R^q f_! W` at a point over `F_(q^r)` is the fibre arithmetic transport `fibArith` (the `r`-th iterate of `fibT`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}}
  {f : X ⟶ B} {c : Cpt f} (d : CptIso c c) (W : WeilSh Λ d.eX)

/-- **P4, iterate form**: under `pbcEquivC` at `s`, the arithmetic stalk Frobenius `arithPt` of `R^q f_! W` at a
point over `F_(q^r)` is the fibre arithmetic transport `fibArith` (the `r`-th iterate of `fibT`). -/
theorem pbcEquivC_arithPt (hG : ∀ t : Spec (CommRingCat.of K) ⟶ B, PBCGood Λ c.fbar (kPt t)) (q r : ℕ)
    (s : Spec (CommRingCat.of K) ⟶ B) (h : IsPtOver (sigK τ) d.eB r s)
    (y : ((kPt s).stalkF Λ).obj (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G))) :
    Ewia (pbcEquivC c (kPt s) (hG s) W.G q) ((arithPt τ d.eB (rshriekW d q W) r s h).hom y) =
      Ewa (fibArith τ d W q r s h) (Ewia (pbcEquivC c (kPt s) (hG s) W.G q) y) :=
  chainS (pbcEquivC_stkEq d W hG q (show orbitPt (sigK τ) d.eB s r = s from h)) (pbcEquivC_orbT τ d W hG q r s)
    (transH_apply (fibOrb τ d W q r s) (fibEqH d W q (show orbitPt (sigK τ) d.eB s r = s from h)))
    (fun _ => by rfl) y

end RamanujanPetersson.EtArithP

end

end


