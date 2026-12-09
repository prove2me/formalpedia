-- Prove2me | Definitions.hex_90.hex_11.Def_RPLib_FX_EtArithB2_029
-- name    : RPLib_FX_EtArithB2_029
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:44:48.796786+00:00
-- url     : https://prove2.me/theorems/9011ffd6-8c82-55cc-92a2-97080a97f85b
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 029
-- statement:
--   File 029 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResFibT`: S4-EtArith-B2 (9) R5a': the fibre transport `fibT` is natural in Weil maps
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_99.hex_f2.Def_RPLib_FX_EtArithB2_026

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 029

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

* `S4.Def_RP_EtArith_B2_ResFibT`: S4-EtArith-B2 (9) R5a': the fibre transport `fibT` is natural in Weil maps
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResFibT =====
section

/-!
# S4-EtArith-B2 (9) R5a': the fibre transport `fibT` is natural in Weil maps

**`fibT_natural`**: for a map of Weil sheaves `a : W ⟶ W'`, the fibre transport `fibT` of S4-EtArith-P commutes
with `Hmap` of `ext_s ((pull ι_s).map a)` (`trEG_natural`, then `Hiso_Hmap` with `fibCoef_natural_ext`).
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

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B}
  {c : Cpt f} (d : CptIso c c)

/-- **The fibre transport `fibT` is natural in Weil maps.** -/
theorem fibT_natural [IsSepClosed K] {W W' : WeilSh Λ d.eX} (a : WeilHom Λ W W')
    (s : Spec (CommRingCat.of K) ⟶ B) (q : ℕ)
    (x : H Λ (((fibCpt c (kPt s)).ext Λ).obj ((pull (cptιX c (kPt s)) Λ).obj W.G)) q) :
    Ewa (fibT τ d W' s q) (Hmap Λ (((fibCpt c (kPt s)).ext Λ).map ((pull (cptιX c (kPt s)) Λ).map a.a)) q x) =
      Hmap Λ (((fibCpt c (kPt (movePt (sigK τ) d.eB s))).ext Λ).map
        ((pull (cptιX c (kPt (movePt (sigK τ) d.eB s))) Λ).map a.a)) q (Ewa (fibT τ d W s q) x) := by
  rw [fibT, fibT, transH_apply, transH_apply]
  refine (congrArg (Ewa _) (trEG_natural (itCptIso d (sigK τ) (movePt_sq (sigK τ) d.eB s))
    ((pull (itgX c s) Λ).map a.a) q x)).trans ?_
  exact Hiso_Hmap _ _ _ _ (fibCoef_natural_ext τ d a s) q _

end RamanujanPetersson.EtArithB2

end

end


