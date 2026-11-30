-- Prove2me | Definitions.hex_ed.hex_c9.Def_RPLib_FX_EtPBCC3_017
-- name    : RPLib_FX_EtPBCC3_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T11:10:01.951401+00:00
-- url     : https://prove2.me/theorems/edc9d137-3ebd-52df-9046-fb5bcc5acfed
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 017
-- statement:
--   File 017 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_LinB`: S4-EtPBC-C3, part 3a: `H^(n+2)_c(A^1, Λ) ≃ₗ[Λ] H^(n+2)(P^1, Λ_{A^1})` (Nonempty)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_ad.hex_4e.Def_RPLib_FX_EtPBCC3_014

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 017

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_LinB`: S4-EtPBC-C3, part 3a: `H^(n+2)_c(A^1, Λ) ≃ₗ[Λ] H^(n+2)(P^1, Λ_{A^1})` (Nonempty)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_LinB =====
section

/-!
# S4-EtPBC-C3, part 3a: `H^(n+2)_c(A^1, Λ) ≃ₗ[Λ] H^(n+2)(P^1, Λ_{A^1})` (Nonempty)

`A1.hcEquivP1` made `Λ`-linear, first half: `closedHL` then `HisoL` along `A1.lshIso`.
One `Nonempty` theorem per file: the kernel check of these linear chains is the cost
(`scratch/kb/kernel_tax_linear_chain_c3.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin

universe u

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- **`H^(n+2)_c(A^1, Λ) ≃ₗ[Λ] H^(n+2)(P^1, Λ_{A^1})`** (`closedHL`, then `A1.lshIso`). -/
theorem A1.nonempty_hcEquivCutL [IsAlgClosed K] (n : ℕ) :
    Nonempty ((A1.cpt K).Hc Λ Set.univ (unitSh Λ (A1 K)) (n + 2) ≃ₗ[Λ]
      H Λ (cut Λ (Set.univ ∩ ((chartA1 K).opensRange : Set (P1 K))) (unitSh Λ (P1 K))) (n + 2)) :=
  ⟨(closedHL Λ (A1.cpt K).i ((lsh (A1.cpt K).j Λ).obj (cut Λ Set.univ (unitSh Λ (A1 K)))) (n + 2)).trans
      (HisoL Λ (A1.lshIso K Λ) (n + 2))⟩

end RamanujanPetersson.EtPBC.C3

end

end


