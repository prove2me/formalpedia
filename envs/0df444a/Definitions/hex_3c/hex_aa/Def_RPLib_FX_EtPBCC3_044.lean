-- Prove2me | Definitions.hex_3c.hex_aa.Def_RPLib_FX_EtPBCC3_044
-- name    : RPLib_FX_EtPBCC3_044
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T23:41:44.322906+00:00
-- url     : https://prove2.me/theorems/3caa1e8f-d88c-58f8-9624-0a0e98b5098f
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 044
-- statement:
--   File 044 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_AnHc`: S4-EtPBC-C3, part 13: `H^q_c(A^(n+1)_K, Λ(n+1))`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_7f.hex_2b.Def_RPLib_FX_EtPBCC3_043

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 044

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_AnHc`: S4-EtPBC-C3, part 13: `H^q_c(A^(n+1)_K, Λ(n+1))`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_AnHc =====
section

/-!
# S4-EtPBC-C3, part 13: `H^q_c(A^(n+1)_K, Λ(n+1))`

`H^q_c(A^(n+1)_K, F) ≃ₗ (R^q pr_! F)_s` at the geometric point of `Spec K` (`nonempty_stalkFibL`,
`nonempty_hcFibL`, the tower `isTower_An`), then part 11:

* **`An.hc_eq_zero`**, **`An.hc_tw_eq_zero`**: `H^q_c(A^(n+1)_K, Λ) = H^q_c(A^(n+1)_K, Λ(k)) = 0`, `q ≠ 2n + 2`;
* **`An.nonempty_hcEquivL`**: `H^(2n+2)_c(A^(n+1)_K, Λ(n+1)) ≃ₗ[Λ] Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLin

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- `H^q_c(A^(n+1)_K, Λ(k)) = 0` for `q ≠ 2n + 2`. -/
theorem An.hc_tw_eq_zero (n : ℕ) (k : ℤ) (q : ℕ) (hq : q ≠ 2 * n + 2)
    (e : (An.cpt K (n + 1)).Hc Λ Set.univ (tw K Λ (l ^ m) (An K (n + 1)) k) q) : e = 0 :=
  (Hiso Λ (((An.cpt K (n + 1)).ext Λ).mapIso ((cutFunctor Λ Set.univ).mapIso
    (twTrivL K Λ l hl m hΛ (An K (n + 1)) k))) q).injective
    ((An.hc_eq_zero K Λ p l hl m hΛ n q hq _).trans (map_zero _).symm)

include p hl hΛ in
/-- **`H^(2n+2)_c(A^(n+1)_K, Λ(n+1)) ≃ₗ[Λ] Λ`.** -/
theorem An.nonempty_hcEquivL (n : ℕ) :
    Nonempty ((An.cpt K (n + 1)).Hc Λ Set.univ (tw K Λ (l ^ m) (An K (n + 1)) (n + 1)) (2 * n + 2) ≃ₗ[Λ] Λ) := by
  obtain ⟨e1⟩ := nonempty_stalkFibL (An.cpt K (n + 1)) (geomPtAt (specPt K))
    (IsTower.good K Λ p l hl m hΛ (𝟙 _) (geomPtAt (specPt K)) (isTower_An K n))
    (tw K Λ (l ^ m) (An K (n + 1)) (n + 1)) (2 * n + 2)
  obtain ⟨e2⟩ := nonempty_hcFibL (An.cpt K (n + 1)) (geomPtAt (specPt K))
    (tw K Λ (l ^ m) (An K (n + 1)) (n + 1)) (2 * n + 2)
  exact ⟨(e1.trans e2).symm.trans (((geomPtAt (specPt K)).stalkF Λ).mapIso (An.rTrTwK K Λ p l hl m hΛ n) ≪≫
    constStalkIso Λ _ (ModuleCat.of Λ Λ)).toLinearEquiv⟩

end RamanujanPetersson.EtPBC.C3

end

end


