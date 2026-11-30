-- Prove2me | Definitions.hex_f8.hex_76.Def_RPLib_FX_EtPBCC3_033
-- name    : RPLib_FX_EtPBCC3_033
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T14:53:46.395077+00:00
-- url     : https://prove2.me/theorems/f876b9d3-3541-5d07-96d2-d0f1efeb5166
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 033
-- statement:
--   File 033 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_TrL`: S4-EtPBC-C3, part 5b: the named trace `tr : H^2_c(A^1_K, Λ(1)) ≃ₗ[Λ] Λ`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_6f.hex_f5.Def_RPLib_FX_EtPBCC3_031

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 033

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_TrL`: S4-EtPBC-C3, part 5b: the named trace `tr : H^2_c(A^1_K, Λ(1)) ≃ₗ[Λ] Λ`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_TrL =====
section

/-!
# S4-EtPBC-C3, part 5b: the named trace `tr : H^2_c(A^1_K, Λ(1)) ≃ₗ[Λ] Λ`

**`tr K Λ l hl m hΛ`**: `H^2_c(A^1_K, Λ(1)) ≃ₗ[Λ] H^2_c(A^1_K, Λ)` through `twTrivL` (the chosen primitive root
`zetaL`), then a chosen `Λ`-linear `H^2_c(A^1_K, Λ) ≃ₗ[Λ] Λ` (`A1.nonempty_hc2EquivL` for `l^(m+1)`, which also kills
`Λ`; this covers `m = 0`). It replaces the additive `Nonempty` `A1.nonempty_hc2Equiv`. Canonicity (independence of
`ζ`) is not consumed downstream.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **The trace** `tr : H^2_c(A^1_K, Λ(1)) ≃ₗ[Λ] Λ`. -/
def tr : (A1.cpt K).Hc Λ Set.univ (tw K Λ (l ^ m) (A1 K) 1) 2 ≃ₗ[Λ] Λ :=
  (HisoL Λ (((A1.cpt K).ext Λ).mapIso ((cutFunctor Λ Set.univ).mapIso (twTrivL K Λ l hl m hΛ (A1 K) 1))) 2).trans
    (Classical.choice (A1.nonempty_hc2EquivL K (Nat.succ_pos m) hl (lpow_succ_cast l m hΛ)))

end RamanujanPetersson.EtPBC.C3

end

end


