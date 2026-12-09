-- Prove2me | Definitions.hex_3b.hex_0b.Def_RPLib_FX_EtArithB2_016
-- name    : RPLib_FX_EtArithB2_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:28:05.99256+00:00
-- url     : https://prove2.me/theorems/3b0b1d90-5ea3-58eb-ace8-9477850afca3
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 016
-- statement:
--   File 016 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
--   * `S4.Def_RP_EtArith_P_P4Fr`: S4-EtArith-P, part Pa7d' (row P4-ARITH): `frobW`
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_28.hex_17.Def_RPLib_FX_EtArithB2_006
import Definitions.hex_b7.hex_c7.Def_RPLib_FX_EtArithB2_012

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 016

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

* `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
* `S4.Def_RP_EtArith_P_P4Fr`: S4-EtArith-P, part Pa7d' (row P4-ARITH): `frobW`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResFibC =====
section

/-!
# S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars

Generic forms `fibCoefG`, `fibTG` (all cells free variables, so the kernel never meets a concrete cell),
`fibCoefG_res`, **`fibTG_res`** (abstract category lemmas `coef_gen`, `tg_gen`), and the two-ring application
wrapper `Ewr` (statements written with `Ewa`/`Ewr` avoid re-checking the `→+`/`≃+` coercion instances on `Ext`
groups in the kernel, about 3-6 s per declaration). The concrete forms are in `ResFibCT`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

section Gen

variable {X₂ B₂ X₁ B₁ Y : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}

/-- Generic fibre transport: `trEG` along `D`, then `fibCoefG`. -/
def fibTG (R : Type u) [CommRing R] (D : CptIso c₂ c₁) (g₁ : X₁ ⟶ Y) (g₂ : X₂ ⟶ Y) (σ : Y ≅ Y)
    (h : g₂ ≫ σ.hom = D.eX.hom ≫ g₁) (W : WeilSh R σ) (q : ℕ) :
    HEqv ((c₁.ext R).obj ((pull g₁ R).obj W.G)) ((c₂.ext R).obj ((pull g₂ R).obj W.G)) q :=
  transH (trEG D ((pull g₁ R).obj W.G) q) (Hiso R ((c₂.ext R).mapIso (fibCoefG R D.eX.hom g₁ g₂ σ h W)) q)

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

omit [CommRing Λ'] in
theorem fibTG_apply (D : CptIso c₂ c₁) (g₁ : X₁ ⟶ Y) (g₂ : X₂ ⟶ Y) (σ : Y ≅ Y)
    (h : g₂ ≫ σ.hom = D.eX.hom ≫ g₁) (W : WeilSh Λ σ) (q : ℕ) (x : H Λ ((c₁.ext Λ).obj ((pull g₁ Λ).obj W.G)) q) :
    Ewa (fibTG Λ D g₁ g₂ σ h W q) x =
      Hmap Λ ((c₂.ext Λ).map (fibCoefG Λ D.eX.hom g₁ g₂ σ h W).hom) q (Ewa (trEG D ((pull g₁ Λ).obj W.G) q) x) := by
  rw [fibTG]
  erw [transH_apply]
  exact Hiso_eq_Hmap _ q _

end Gen

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_P_P4Fr =====
section

/-!
# S4-EtArith-P, part Pa7d' (row P4-ARITH): `frobW`

S4-EtArith-A `pbcEquiv_frob` for `c.ext W` (the Weil sheaf `extW`) through `stkT`, in wrapper form (**`frobW`**).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

section P4

variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c) (W : WeilSh Λ d.eX)

/-- S4-EtArith-A `pbcEquiv_frob` for `extW`, through `stkT` (wrapper form). -/
theorem frobW (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ) (hg : PBCGood Λ c.fbar (kPt s))
    (hg' : PBCGood Λ c.fbar (kPt (movePt (sigK τ) d.eB s))) (y : ((kPt s).stalkF Λ).obj (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G))) :
    Ewia (pbcEquiv c.fbar (kPt (movePt (sigK τ) d.eB s)) hg' ((c.ext Λ).obj W.G) q) ((stkT τ d.eB (rshriekW d q W) s).hom y) =
      Ewha (Hmap Λ ((pull (fibι c.fbar (kPt (movePt (sigK τ) d.eB s))) Λ).map ((extTr d Λ).hom.app W.G ≫ (c.ext Λ).map W.φ.hom)) q)
        ((sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).fibH ((c.ext Λ).obj W.G) q (Ewia (pbcEquiv c.fbar (kPt s) hg ((c.ext Λ).obj W.G) q) y)) :=
  (congrArg (Ewia (pbcEquiv c.fbar (kPt (movePt (sigK τ) d.eB s)) hg' ((c.ext Λ).obj W.G) q)) (stkT_ext_apply τ d W s q y)).trans
    (pbcEquiv_frob τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s) hg hg' (extW d W) q y)

end P4

end RamanujanPetersson.EtArithP

end

end


