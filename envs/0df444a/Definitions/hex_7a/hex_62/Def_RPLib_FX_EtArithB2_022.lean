-- Prove2me | Definitions.hex_7a.hex_62.Def_RPLib_FX_EtArithB2_022
-- name    : RPLib_FX_EtArithB2_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:38:14.903905+00:00
-- url     : https://prove2.me/theorems/7a62bb5e-6004-57dd-a946-e3d3bfdf5bec
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 022
-- statement:
--   File 022 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResFibNat`: S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_ed.hex_08.Def_RPLib_FX_EtArithB2_019

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 022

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

* `S4.Def_RP_EtArith_B2_ResFibNat`: S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResFibNat =====
section

/-!
# S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps

For a map of Weil sheaves `a : W ⟶ W'` on `(X, d.eX)`:
* `pullH_natural`, `trEG_natural`: `pullH` and the transport `trEG` along a `CptIso` are natural in the sheaf;
* `coefNat` (generic) and `fibCoef_natural`: the fibre coefficient iso `fibCoef` commutes with `a`;
(`fibT_natural` is in `ResFibT`.)
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ : Type u} [CommRing Λ]

/-- `pullH` is natural in the sheaf. -/
theorem pullH_natural {X₀ Y₀ : Scheme.{u}} (e : X₀ ⟶ Y₀) [IsIso e] {F F' : EtSh Λ Y₀} (b : F ⟶ F') (n : ℕ)
    (x : H Λ F n) :
    Ewa (EtArithP.pullH e F' n) (Hmap Λ b n x) =
      Hmap Λ ((pull e Λ).map b) n (Ewa (EtArithP.pullH e F n) x) := by
  rw [pullH_apply, pullH_apply, Hmap_apply, Hmap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

section TrG

end TrG

section P4

end P4

end RamanujanPetersson.EtArithB2

end

end


