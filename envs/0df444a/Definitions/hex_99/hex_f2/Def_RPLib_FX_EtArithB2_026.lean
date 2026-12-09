-- Prove2me | Definitions.hex_99.hex_f2.Def_RPLib_FX_EtArithB2_026
-- name    : RPLib_FX_EtArithB2_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:41:27.983667+00:00
-- url     : https://prove2.me/theorems/99f2c369-0fd3-5994-9c9f-d2cbaea30c64
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 026
-- statement:
--   File 026 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResFibNat`: S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps
--   * `S4.Def_RP_EtArith_B2_ResLvlSur`: S4-EtArith-B2 (9) R6b: the level map is surjective
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_7a.hex_62.Def_RPLib_FX_EtArithB2_022
import Definitions.hex_5d.hex_76.Def_RPLib_FX_EtArithB2_023

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 026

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
* `S4.Def_RP_EtArith_B2_ResLvlSur`: S4-EtArith-B2 (9) R6b: the level map is surjective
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

section TrG

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- `trEG d` is natural in the sheaf. -/
theorem trEG_natural {G G' : EtSh Λ X₁} (a : G ⟶ G') (n : ℕ) (x : H Λ ((c₁.ext Λ).obj G) n) :
    Ewa (trEG d G' n) (Hmap Λ ((c₁.ext Λ).map a) n x) =
      Hmap Λ ((c₂.ext Λ).map ((pull d.eX.hom Λ).map a)) n (Ewa (trEG d G n) x) := by
  rw [trEG, trEG, transH_apply, transH_apply, pullH_natural]
  simp only [Ewa, Hiso, extIsoRight_apply, Hmap_apply, ext_comp_mk₀_comp_mk₀]
  rw [extTrApp_natural]

end TrG

section P4

end P4

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLvlSur =====
section

/-!
# S4-EtArith-B2 (9) R6b: the level map is surjective

For `red : K' ⟶ resSc K` an epimorphism, `lvl` is surjective in degree `q` when `H^(q+1)` of the fibre of
`kernel red` vanishes (**`lvl_surjective`**; the Ext long exact sequence on the fibre, `hmap_surjective` and
`fibSC_shortExact`), or when `(R^(q+1) f_! (kernel red))_s = 0` (**`lvl_surjective_of_stalk`**).
`compLvl_surjective` is the algebra.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

section Alg

end Alg

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

universe u

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- **The level map is surjective** when `red` is epi and `(R^(q+1) f_! (kernel red))_s = 0`. -/
theorem lvl_surjective_of_stalk (hg' : PBCGood Λ' c.fbar s) (hg : PBCGood Λ c.fbar s)
    {K' : EtSh Λ' X} {K : EtSh Λ X} (red : K' ⟶ (resSc φ X).obj K) [Epi red] (q : ℕ)
    (hb : Function.Bijective (resH φ _ (fibSh c s Λ K) q))
    (h0 : IsZero ((s.stalkF Λ').obj ((c.Rshriek Λ' (q + 1)).obj (kernel red)))) :
    Function.Surjective (lvl c s φ hg' hg red q hb) := by
  have : Subsingleton (ToType ((s.stalkF Λ').obj ((c.Rshriek Λ' (q + 1)).obj (kernel red)))) :=
    ModuleCat.subsingleton_of_isZero h0
  refine lvl_surjective c s φ hg' hg red q hb fun z => ?_
  rw [← (pbcEquivC c s hg' (kernel red) (q + 1)).apply_symm_apply z,
    Subsingleton.elim ((pbcEquivC c s hg' (kernel red) (q + 1)).symm z) 0, map_zero]

end RamanujanPetersson.EtArithB2

end

end


