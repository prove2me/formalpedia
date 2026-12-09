-- Prove2me | Definitions.hex_46.hex_46.Def_RPLib_FX_EtArithB2_027
-- name    : RPLib_FX_EtArithB2_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:41:06.849548+00:00
-- url     : https://prove2.me/theorems/4646af5e-871a-5eb9-9ffe-4ab43389d4fa
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 027
-- statement:
--   File 027 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResPHR`: S4-EtArith-B2 (9) R5-B B1: `pullH` commutes with `resH`, part B
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_5c.hex_ad.Def_RPLib_FX_EtArithB2_020
import Definitions.hex_60.hex_94.Def_RPLib_FX_EtArithB2_021

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 027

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

* `S4.Def_RP_EtArith_B2_ResPHR`: S4-EtArith-B2 (9) R5-B B1: `pullH` commutes with `resH`, part B
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResPHR =====
section

/-!
# S4-EtArith-B2 (9) R5-B B1: `pullH` commutes with `resH`, part B

* `resR`: the right side `(pullResApp)⁻¹ (res (e^* x))` as an `Ext` composite;
* **`pullH_resE`**: `e^*(res x) = (pullResApp)⁻¹ (res (e^* x))` on `H^n` (`Ewa`/`EwrH` form), from `resL`,
  `pullRes_gen` and `resR`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

theorem pullH_resE {X₀ Y₀ : Scheme.{u}} (e : X₀ ⟶ Y₀) [IsIso e] (F : EtSh Λ Y₀) (n : ℕ) (x : H Λ F n) :
    EtArithP.Ewa (EtArithP.pullH e ((resSc φ Y₀).obj F) n) (EwrH (resH φ Y₀ F n) x) =
      EtArithP.Ewa (Hiso Λ' (pullResApp φ e F).symm n) (EwrH (resH φ X₀ ((pull e Λ).obj F) n)
        (EtArithP.Ewa (EtArithP.pullH e F n) x)) :=
  (resL φ e F n x).trans ((pullRes_gen (resSc φ Y₀) (pull e Λ) (pull e Λ') (resSc φ X₀) (unitSc φ Y₀) (unitSc φ X₀)
    (pullUnit Λ e).hom (pullUnit Λ' e).hom (pullResIso φ e) _ rfl (pullUnit_res φ e) _ rfl n x).trans
    (resR φ e F n x).symm)

end RamanujanPetersson.EtArithB2

end

end


