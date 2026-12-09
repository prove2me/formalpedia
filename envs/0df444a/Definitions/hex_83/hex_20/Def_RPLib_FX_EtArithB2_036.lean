-- Prove2me | Definitions.hex_83.hex_20.Def_RPLib_FX_EtArithB2_036
-- name    : RPLib_FX_EtArithB2_036
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:01:09.267594+00:00
-- url     : https://prove2.me/theorems/83204f54-59d9-5336-bc8e-87a89d01cbd9
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 036
-- statement:
--   File 036 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResFibCT`: S4-EtArith-B2 (10b) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_9f.hex_e6.Def_RPLib_FX_EtArithB2_018
import Definitions.hex_b2.hex_a4.Def_RPLib_FX_EtArithB2_030

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 036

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

* `S4.Def_RP_EtArith_B2_ResFibCT`: S4-EtArith-B2 (10b) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResFibCT =====
section

/-!
# S4-EtArith-B2 (10b) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars

The concrete `fibCoef`, `fibT` are `rfl`-instances of `fibCoefG`, `fibTG` (`fibCoef_eq_gen`, `fibT_eq_gen`), giving
**`fibCoef_res`** and **`fibT_res`** (the latter in `Ewa`/`Ewr` form).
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

/-- **`fibT` commutes with `resH`** (fibre comparison isos `fibResIsoG` on both sides; `Ewa`/`Ewr` form). -/
theorem fibT_res (W : WeilSh Λ d.eX) (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ)
    (x : H Λ (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q) :
    Ewa (fibT τ d (resW φ W) s q)
        (Ewa (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G).symm q) (Ewr (resH φ _ _ q) x)) =
      Ewa (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt (movePt (sigK τ) d.eB s)))
          (cptιX c (kPt (movePt (sigK τ) d.eB s))) W.G).symm q)
        (Ewr (resH φ _ _ q) (Ewa (fibT τ d W s q) x)) := by
  rw [fibT_eq_gen, fibT_eq_gen]
  exact fibTG_res φ _ _ _ _ _ W q x

end P4

end RamanujanPetersson.EtArithB2

end

end


