-- Prove2me | Definitions.hex_63.hex_07.Def_RPLib_FX_EtPBCC3_038
-- name    : RPLib_FX_EtPBCC3_038
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T16:46:32.8134+00:00
-- url     : https://prove2.me/theorems/6307ad60-ac62-5407-ab8b-dedd167e1047
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 038
-- statement:
--   File 038 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_A1HcAll`: S4-EtCompact, O8 complete: `H^*_c(A¹, Λ)` with constant coefficients
--   * `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_11.hex_b5.Def_RPLib_FX_EtPBCC3_037

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 038

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_A1HcAll`: S4-EtCompact, O8 complete: `H^*_c(A¹, Λ)` with constant coefficients
* `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_A1HcAll =====
section

/-!
# S4-EtCompact, O8 complete: `H^*_c(A¹, Λ)` with constant coefficients

`k` algebraically closed, `ℓ ≠ char k` prime, `ℓ^m = 0` in `Λ`, `m > 0`; compact supports in the compactification
`A¹ ⊆ P¹` (`A1.cpt`):

* `H^0_c(A¹, Λ) = 0`, `H^1_c(A¹, Λ) = 0`, `H^2_c(A¹, Λ) ≃+ Λ`, and **`H^(n+3)_c(A¹, Λ) = 0`** (`A1.hc_add_three_eq_zero`);
* `A1.hc_summary` collects the four statements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
  (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **`H^*_c(A¹, Λ)`**: `0, 0, Λ, 0, 0, …`. -/
theorem A1.hc_summary (hm : 0 < m) :
    (∀ e : (A1.cpt k).Hc Λ Set.univ (unitSh Λ (A1 k)) 0, e = 0) ∧
    (∀ e : (A1.cpt k).Hc Λ Set.univ (unitSh Λ (A1 k)) 1, e = 0) ∧
    Nonempty ((A1.cpt k).Hc Λ Set.univ (unitSh Λ (A1 k)) 2 ≃+ Λ) ∧
    ∀ (n : ℕ) (e : (A1.cpt k).Hc Λ Set.univ (unitSh Λ (A1 k)) (n + 3)), e = 0 := by
  have hlm : ((l ^ m : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hl
  exact ⟨A1.hc_zero_eq_zero k Λ, A1.hc_one_eq_zero k hlm hΛ, A1.nonempty_hc2Equiv k hm hl hΛ,
    A1.hc_add_three_eq_zero k l hl m hΛ⟩

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtPBC_C3_AnInd =====
section

/-!
# S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`

By induction through the relative one-row Leray isomorphism `anRelIso` of `S4-EtLeray` (fibres of
`An.projCpt K n = A1.cptOver K (An.toSpecK K n)`: `A1.isZero_rshriek_unit`, `A1.rUnit`), starting from `an1RIso`:

* **`An.isZero_rshriek`**: `R^q pr_! Λ = 0` for `q ≠ 2n + 2` (`pr : A^(n+1)_K ⟶ Spec K`);
* **`An.rTrK n`**: `R^(2n+2) pr_! Λ ≅ Λ`; **`An.rTrTwK n`**: `R^(2n+2) pr_! Λ(n+1) ≅ Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- `R^2 (A^(n+1) ⟶ A^n)_! Λ ≅ Λ`. -/
def An.rProj (n : ℕ) : ((An.projCpt K n).Rshriek Λ 2).obj (unitSh Λ (An K (n + 1))) ≅ unitSh Λ (An K n) :=
  A1.rUnit K Λ p l hl m hΛ (An.toSpecK K n)

end RamanujanPetersson.EtPBC.C3

end

end


