-- Prove2me | Definitions.hex_99.hex_23.Def_RPLib_FX_EtArithB2_025
-- name    : RPLib_FX_EtArithB2_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:40:10.419835+00:00
-- url     : https://prove2.me/theorems/9923b09f-0732-5798-93d4-e88bef16bfe1
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 025
-- statement:
--   File 025 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResLvlS`: S4-EtArith-B2 (9) R4e: the level map is semilinear
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_0a.hex_32.Def_RPLib_FX_EtArithB2_014
import Definitions.hex_5d.hex_76.Def_RPLib_FX_EtArithB2_023

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 025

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

* `S4.Def_RP_EtArith_B2_ResLvlS`: S4-EtArith-B2 (9) R4e: the level map is semilinear
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResLvlS =====
section

/-!
# S4-EtArith-B2 (9) R4e: the level map is semilinear

**`lvl_smul`**: `lvl (r • y) = φ r • lvl y` (one application of `compLvl_smul`: `pbcEquivC_smul`, `HmapL`,
`HisoL`, `resH_smul`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLin

universe u

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- **The level map is semilinear**: `lvl (r • y) = φ r • lvl y`. -/
theorem lvl_smul (hg' : PBCGood Λ' c.fbar s) (hg : PBCGood Λ c.fbar s) {K' : EtSh Λ' X} {K : EtSh Λ X}
    (red : K' ⟶ (resSc φ X).obj K) (q : ℕ) (hb : Function.Bijective (resH φ _ (fibSh c s Λ K) q)) (r : Λ')
    (y : ToType ((s.stalkF Λ').obj ((c.Rshriek Λ' q).obj K'))) :
    lvl c s φ hg' hg red q hb (r • y) = φ r • lvl c s φ hg' hg red q hb y :=
  compLvl_smul φ _ _ _ _ hb _ (pbcEquivC_smul c s hg' K' q)
    (fun r z => (HmapL Λ' (((fibCpt c s).ext Λ').map ((pull (cptιX c s) Λ').map red)) q).map_smul r z)
    (fun r z => (HisoL Λ' (fibResIsoG φ (fibCpt c s) (cptιX c s) K) q).map_smul r z)
    (resH_smul φ _ (fibSh c s Λ K) q) (pbcEquivC_smul c s hg K q) r y

end RamanujanPetersson.EtArithB2

end

end


