-- Prove2me | Definitions.hex_3f.hex_c7.Def_RPLib_FX_EtArithB2_028
-- name    : RPLib_FX_EtArithB2_028
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:44:12.034605+00:00
-- url     : https://prove2.me/theorems/3fc7bece-94d4-57e4-9480-1ccb0dbcb450
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 028
-- statement:
--   File 028 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_P4Pt`: S4-EtArith-P, part Pa7e (row P4-ARITH): proper base change at a `K`-point and its `σ`-move (pair form)
--   * `S4.Def_RP_EtArith_B2_ResLvlT`: S4-EtArith-B2 (9) R6: level compatibility at a closed stalk
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_70.hex_b3.Def_RPLib_FX_EtArithB2_024
import Definitions.hex_99.hex_23.Def_RPLib_FX_EtArithB2_025

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 028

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

* `S4.Def_RP_EtArith_P_P4Pt`: S4-EtArith-P, part Pa7e (row P4-ARITH): proper base change at a `K`-point and its `σ`-move (pair form)
* `S4.Def_RP_EtArith_B2_ResLvlT`: S4-EtArith-B2 (9) R6: level compatibility at a closed stalk
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_P4Pt =====
section

/-!
# S4-EtArith-P, part Pa7e (row P4-ARITH): proper base change at a `K`-point and its `σ`-move (pair form)

**`pbcEquivC_stkT`** (P4, pair form, wrapper form): `pbcEquivC` at `s' = movePt s` of the Weil stalk transport
`stkT` of `R^q f_! W` is the fibre transport `fibT` of `pbcEquivC` at `s`. (`Ewia e y = e y`, `Ewa e x = e x` by
`rfl`; the wrappers keep the kernel off the raw `HasExt` instance of `H`.)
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

/-- **P4 at a `K`-point, pair form**: `pbcEquivC` at `s' = movePt s` of the Weil stalk transport `stkT` of
`R^q f_! W` is the fibre transport `fibT` of `pbcEquivC` at `s`. -/
theorem pbcEquivC_stkT (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ) (hg : PBCGood Λ c.fbar (kPt s))
    (hg' : PBCGood Λ c.fbar (kPt (movePt (sigK τ) d.eB s))) (y : ((kPt s).stalkF Λ).obj (((push c.fbar Λ).rightDerived q).obj ((c.ext Λ).obj W.G))) :
    Ewia (pbcEquivC c (kPt (movePt (sigK τ) d.eB s)) hg' W.G q) ((stkT τ d.eB (rshriekW d q W) s).hom y) =
      Ewa (fibT τ d W s q) (Ewia (pbcEquivC c (kPt s) hg W.G q) y) :=
  chain4 (pbcEquivC_stkTL τ d W s q hg hg') (fibChase τ d W s q) (pbcEquivC_eq c (kPt s) hg W.G q) y

end P4

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLvlT =====
section

/-!
# S4-EtArith-B2 (9) R6: level compatibility at a closed stalk

For a surjective level map `lvl : (R^q f_! K')_s → (R^q f_! K)_s` (`lvl_surjective`, `lvl_surjective_of_stalk`):
* **`lvl_tens_bijective`**: `Λ ⊗[Λ'] (R^q f_! K')_s ≅ (R^q f_! K)_s` (`tensLvl`, `a ⊗ y ↦ a • lvl y`) when both
  stalks are free of the same rank `r` and `Λ` is finite;
* **`lvlBasis`**: `lvl` maps a `Λ'`-basis of `(R^q f_! K')_s` to a `Λ`-basis of `(R^q f_! K)_s` (`lvlBasis_apply`)
  when the latter has a basis with the same index type.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

universe u

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

/-- **`G' ⊗ Λ ≅ G` at a closed stalk**: `Λ ⊗[Λ'] (R^q f_! K')_s → (R^q f_! K)_s` is bijective. -/
theorem lvl_tens_bijective [Finite Λ] (hg' : PBCGood Λ' c.fbar s) (hg : PBCGood Λ c.fbar s)
    {K' : EtSh Λ' X} {K : EtSh Λ X} (red : K' ⟶ (resSc φ X).obj K) (q : ℕ)
    (hb : Function.Bijective (resH φ _ (fibSh c s Λ K) q))
    (hs : Function.Surjective (lvl c s φ hg' hg red q hb)) (r : ℕ)
    (eM' : ToType ((s.stalkF Λ').obj ((c.Rshriek Λ' q).obj K')) ≃ₗ[Λ'] (Fin r → Λ'))
    (eM : ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj K)) ≃ₗ[Λ] (Fin r → Λ)) :
    letI := φ.toAlgebra
    Function.Bijective (tensLvl φ (lvl c s φ hg' hg red q hb) (lvl_smul c s φ hg' hg red q hb)) :=
  tensLvl_bijective φ _ _ hs r eM' eM

end RamanujanPetersson.EtArithB2

end

end


