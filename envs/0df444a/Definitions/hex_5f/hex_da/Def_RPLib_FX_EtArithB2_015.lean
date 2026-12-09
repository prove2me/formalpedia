-- Prove2me | Definitions.hex_5f.hex_da.Def_RPLib_FX_EtArithB2_015
-- name    : RPLib_FX_EtArithB2_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:27:18.876512+00:00
-- url     : https://prove2.me/theorems/5fdae5f0-0140-5a00-9d99-c32a381c6e41
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 015
-- statement:
--   File 015 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResLvl`: S4-EtArith-B2 (9) R4: the level map at a geometric point
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_f5.hex_cb.Def_RPLib_FX_EtArithB2_011

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 015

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

* `S4.Def_RP_EtArith_B2_ResLvl`: S4-EtArith-B2 (9) R4: the level map at a geometric point
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResLvl =====
section

/-!
# S4-EtArith-B2 (9) R4: the level map at a geometric point

For `c : Cpt f`, a geometric point `s` with `PBCGood` over both rings and `red : K' ⟶ resSc K` (`Λ'`-sheaves),
**`lvl φ c s hg' hg red q hb : (R^q f_! K')_s →+ (R^q f_! K)_s`** is
`pbcEquivC⁻¹ ∘ resH⁻¹ ∘ Hiso (fibResIsoG) ∘ Hmap (ext_s (red|X_s)) ∘ pbcEquivC` (`compLvl`), given that `resH` is
bijective on the fibre (`hb`; e.g. `resH_bijective_of_card` with `natCard_res_tr`/`natCard_tr`).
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

/-- **The level map** `(R^q f_! K')_s →+ (R^q f_! K)_s` along `red : K' ⟶ resSc K`
(unfold: `rw [lvl, compLvl_apply]`). -/
def lvl (hg' : PBCGood Λ' c.fbar s) (hg : PBCGood Λ c.fbar s) {K' : EtSh Λ' X} {K : EtSh Λ X}
    (red : K' ⟶ (resSc φ X).obj K) (q : ℕ) (hb : Function.Bijective (resH φ _ (fibSh c s Λ K) q)) :
    ToType ((s.stalkF Λ').obj ((c.Rshriek Λ' q).obj K')) →+ ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj K)) :=
  compLvl (pbcEquivC c s hg' K' q) (Hmap Λ' (((fibCpt c s).ext Λ').map ((pull (cptιX c s) Λ').map red)) q)
    (Hiso Λ' (fibResIsoG φ (fibCpt c s) (cptιX c s) K) q) (resH φ _ (fibSh c s Λ K) q) hb (pbcEquivC c s hg K q)

end RamanujanPetersson.EtArithB2

end

end


