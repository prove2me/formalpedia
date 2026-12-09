-- Prove2me | Definitions.hex_70.hex_b3.Def_RPLib_FX_EtArithB2_024
-- name    : RPLib_FX_EtArithB2_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:41:05.34329+00:00
-- url     : https://prove2.me/theorems/70b3961e-14bb-5020-98a6-61ce7affdd74
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 024
-- statement:
--   File 024 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_P4Ch`: S4-EtArith-P, part Pa7c (row P4-ARITH): the fibre chase
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_b7.hex_c7.Def_RPLib_FX_EtArithB2_012
import Definitions.hex_5c.hex_ad.Def_RPLib_FX_EtArithB2_020

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 024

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

* `S4.Def_RP_EtArith_P_P4Ch`: S4-EtArith-P, part Pa7c (row P4-ARITH): the fibre chase
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_P4Ch =====
section

/-!
# S4-EtArith-P, part Pa7c (row P4-ARITH): the fibre chase

**`fibChase`**: `lhsF` (the left side of P4 at `s`) is `fibT` after `Hiso (extFib)` at `s` (`chaseH` at the fibre
square, sheaf identity `fibSheafId`).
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

/-- **The fibre chase**: `lhsF` is `fibT` after `Hiso (extFib)` at `s`. -/
theorem fibChase (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ) (x : H Λ ((pull (fibι c.fbar (kPt s)) Λ).obj ((c.ext Λ).obj W.G)) q) :
    lhsF τ d W s q x = Ewa (fibT τ d W s q) (Ewa (Hiso Λ (extFib c (kPt s) W.G) q) x) :=
  chaseH (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)).eP.hom x ((sigSqMor τ d.eP d.eB d.hf s (movePt (sigK τ) d.eB s) (movePt_sq (sigK τ) d.eB s)).κApp ((c.ext Λ).obj W.G)) ((pull (fibι c.fbar (kPt (movePt (sigK τ) d.eB s))) Λ).map ((extTr d Λ).hom.app W.G ≫ (c.ext Λ).map W.φ.hom)) (extFib c (kPt (movePt (sigK τ) d.eB s)) W.G) (extFib c (kPt s) W.G)
    (extTrApp (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s)) Λ ((pull (itgX c s) Λ).obj W.G)) (((itCpt c (movePt (sigK τ) d.eB s)).ext Λ).mapIso (fibCoef τ d W s)) (fibSheafId τ d W s)

end P4

end RamanujanPetersson.EtArithP

end

end


