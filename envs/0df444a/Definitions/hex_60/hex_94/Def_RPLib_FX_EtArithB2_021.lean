-- Prove2me | Definitions.hex_60.hex_94.Def_RPLib_FX_EtArithB2_021
-- name    : RPLib_FX_EtArithB2_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:38:39.639316+00:00
-- url     : https://prove2.me/theorems/6094d800-e226-5a77-96be-3db69ec10dab
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 021
-- statement:
--   File 021 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2_ResPH`: S4-EtArith-B2 (9) R5-B B1: `pullH` (iso pullback on `H^n`) and `resH`, part A
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_ed.hex_08.Def_RPLib_FX_EtArithB2_019

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 021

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

* `S4.Def_RP_EtArith_B2_ResPH`: S4-EtArith-B2 (9) R5-B B1: `pullH` (iso pullback on `H^n`) and `resH`, part A
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2_ResPH =====
section

/-!
# S4-EtArith-B2 (9) R5-B B1: `pullH` (iso pullback on `H^n`) and `resH`, part A

* `pullRes_gen`: the generic `Ext` chase (four exact functors `RY, P, P', RX` with `α : RY ⋙ P' ≅ P ⋙ RX`,
  units compatible); unit coherence `pullUnit_res` is in `ResPHU`;
* `EwrH f x = f x` for `f : H^n(F) →+ H^n(G)` across a change of rings (pre-checked `acgH` types);
* `resL`: the left side `e^*(res x)` as an `Ext` composite.
Part B (`ResPHR`): `resR` and `pullH_resE`; `ResPH2`: `pullH_res` in coercion form. The split keeps each
declaration small (kb lean_kernel_H_hasext_unfolded: every `H`/`Ext` crossing pays a per-scheme kernel tax).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

section Gen

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

end Gen

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

theorem resL {X₀ Y₀ : Scheme.{u}} (e : X₀ ⟶ Y₀) [IsIso e] (F : EtSh Λ Y₀) (n : ℕ) (x : H Λ F n) :
    EtArithP.Ewa (EtArithP.pullH e ((resSc φ Y₀).obj F) n) (EwrH (resH φ Y₀ F n) x) =
      (Ext.mk₀ (pullUnit Λ' e).hom).comp (((Ext.mk₀ (unitSc φ Y₀)).comp (x.mapExactFunctor (resSc φ Y₀))
        (zero_add n)).mapExactFunctor (pull e Λ')) (zero_add n) := by
  show EtArithP.Ewa (EtArithP.pullH e ((resSc φ Y₀).obj F) n) (resH φ Y₀ F n x) = _
  rw [EtArithP.pullH_apply, resH, extMapU_apply]

end RamanujanPetersson.EtArithB2

end

end


