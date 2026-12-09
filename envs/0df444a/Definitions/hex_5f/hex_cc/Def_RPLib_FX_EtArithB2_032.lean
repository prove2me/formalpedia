-- Prove2me | Definitions.hex_5f.hex_cc.Def_RPLib_FX_EtArithB2_032
-- name    : RPLib_FX_EtArithB2_032
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:03:57.648166+00:00
-- url     : https://prove2.me/theorems/5fccf58c-be26-5556-b97a-b77d9b97b4af
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 032
-- statement:
--   File 032 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResFibAr`: S4-EtArith-B2 (11) R5-B B4c: the orbit transport and the fibre Frobenius commute with `resH`
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_83.hex_20.Def_RPLib_FX_EtArithB2_036

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 032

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

/-- **The orbit transport `fibOrb` commutes with `resH`.** -/
theorem fibOrb_res (W : WeilSh Λ d.eX) (q i : ℕ) (s : Spec (CommRingCat.of K) ⟶ B)
    (x : H Λ (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q) :
    Ewa (fibOrb τ d (resW φ W) q i s)
        (Ewa (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G).symm q) (Ewr (resH φ _ _ q) x)) =
      Ewa (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt (orbitPt (sigK τ) d.eB s i)))
          (cptιX c (kPt (orbitPt (sigK τ) d.eB s i))) W.G).symm q)
        (Ewr (resH φ _ _ q) (Ewa (fibOrb τ d W q i s) x)) := by
  induction i generalizing s with
  | zero =>
    rw [fibOrb_zero_apply τ d W q s x]
    exact fibOrb_zero_apply τ d (resW φ W) q s _
  | succ i ih =>
    rw [fibOrb_succ_apply τ d W q i s x]
    erw [fibOrb_succ_apply τ d (resW φ W) q i s
      (Ewa (Hiso Λ' (fibResIsoG φ (fibCpt c (kPt s)) (cptιX c (kPt s)) W.G).symm q) (Ewr (resH φ _ _ q) x))]
    rw [fibT_res φ τ d W s q x]
    exact ih _ _

end P4

end RamanujanPetersson.EtArithB2

end

end


