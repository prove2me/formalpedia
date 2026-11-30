-- Prove2me | Definitions.hex_d8.hex_3d.Def_RPLib_FX_EtPBCC3_028
-- name    : RPLib_FX_EtPBCC3_028
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T11:31:42.055667+00:00
-- url     : https://prove2.me/theorems/d83da310-7136-59b3-a8eb-bf6ade746be4
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 028
-- statement:
--   File 028 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_LinB2`: S4-EtPBC-C3, part 3a': `H^(n+2)(P^1, Λ_{A^1}) ≃ₗ[Λ] H^(n+2)(P^1, Λ)` (Nonempty)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_81.hex_c0.Def_RPLib_FX_EtPBCC3_025

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 028

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_LinB2`: S4-EtPBC-C3, part 3a': `H^(n+2)(P^1, Λ_{A^1}) ≃ₗ[Λ] H^(n+2)(P^1, Λ)` (Nonempty)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_LinB2 =====
section

/-!
# S4-EtPBC-C3, part 3a': `H^(n+2)(P^1, Λ_{A^1}) ≃ₗ[Λ] H^(n+2)(P^1, Λ)` (Nonempty)

`A1.hcEquivP1` made `Λ`-linear, second half: the excision isomorphism `P1.extO_bijective` through `HmapL`.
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

/-- **`H^(n+2)(P^1, Λ_{A^1}) ≃ₗ[Λ] H^(n+2)(P^1, Λ)`** (the excision map `extO`, `Λ`-linear; `A1.hcEquivP1`). -/
theorem P1.nonempty_cutA1EquivL [IsAlgClosed K] (n : ℕ) :
    Nonempty (H Λ (cut Λ (Set.univ ∩ ((chartA1 K).opensRange : Set (P1 K))) (unitSh Λ (P1 K))) (n + 2) ≃ₗ[Λ]
      H Λ (unitSh Λ (P1 K)) (n + 2)) :=
  ⟨(LinearEquiv.ofBijective
      (((HisoL Λ (cutIsoCutWV (unitSh Λ (P1 K)) (wvSet_cut (P1.isLocallyClosed_univ K)))
          (n + 2)).symm.toLinearMap.comp
        (HmapL Λ (excComplex (cutOpen (Set.univ : Set (P1 K)))
          (le_sup_left : cutCompl (Set.univ : Set (P1 K)) ≤ cutCompl Set.univ ⊔ (chartA1 K).opensRange)
          (unitSh Λ (P1 K))).f (n + 2))).comp
        (HisoL Λ (cutIsoCutWV (unitSh Λ (P1 K)) (wvSet_U (P1.isLocallyClosed_univ K) (chartA1 K).opensRange))
          (n + 2)).toLinearMap)
      (P1.extO_bijective K Λ (unitSh Λ (P1 K)) n)).trans (HisoL Λ (cutUnivIso (unitSh Λ (P1 K))) (n + 2))⟩

end RamanujanPetersson.EtPBC.C3

end

end


