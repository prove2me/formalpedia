-- Prove2me | Definitions.hex_0e.hex_94.Def_RPLib_FX_EtH2C_019
-- name    : RPLib_FX_EtH2C_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:12:51.771785+00:00
-- url     : https://prove2.me/theorems/0e94d8f0-3d97-5278-b134-4463724f5742
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 019
-- statement:
--   File 019 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_LinB`: S4-EtPBC-C3, part 3a: `H^(n+2)_c(A^1, Λ) ≃ₗ[Λ] H^(n+2)(P^1, Λ_{A^1})` (Nonempty)
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_f6.hex_93.Def_RPLib_FX_EtH2C_015

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 019

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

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


