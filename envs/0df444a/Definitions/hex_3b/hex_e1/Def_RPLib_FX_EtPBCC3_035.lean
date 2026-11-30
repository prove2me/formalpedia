-- Prove2me | Definitions.hex_3b.hex_e1.Def_RPLib_FX_EtPBCC3_035
-- name    : RPLib_FX_EtPBCC3_035
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T15:07:31.758731+00:00
-- url     : https://prove2.me/theorems/3be15d07-98a6-5544-9009-5dea02e51849
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 035
-- statement:
--   File 035 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_A1R`: S4-EtPBC-C3, part 8: `R^2 pr_! Λ(1) ≅ Λ` for `pr : A^1_K ⟶ Spec K`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_a1.hex_dc.Def_RPLib_FX_EtPBCC2_004
import Definitions.hex_d6.hex_a5.Def_RPLib_FX_EtPBCC3_021
import Definitions.hex_bb.hex_4e.Def_RPLib_FX_EtPBCC3_023
import Definitions.hex_f8.hex_76.Def_RPLib_FX_EtPBCC3_033

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 035

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_A1R`: S4-EtPBC-C3, part 8: `R^2 pr_! Λ(1) ≅ Λ` for `pr : A^1_K ⟶ Spec K`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_A1R =====
section

/-!
# S4-EtPBC-C3, part 8: `R^2 pr_! Λ(1) ≅ Λ` for `pr : A^1_K ⟶ Spec K`

**`A1.rTrK`**: the sheaf `R^2 pr_! Λ(1)` on `Spec K` has stalk `≃ₗ H^2_c(A^1_K, Λ(1)) ≃ₗ Λ` (`nonempty_stalkFibL`,
`nonempty_hcFibL`, the trace `tr`), so it is `≅ Λ` (`isoUnitOfStalk`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **`R^2 pr_! Λ(1) ≅ Λ` on `Spec K`** for `pr : A^1_K ⟶ Spec K` (through the trace `tr`). -/
def A1.rTrK : ((A1.cpt K).Rshriek Λ 2).obj (tw K Λ (l ^ m) (A1 K) 1) ≅ unitSh Λ (Spec (CommRingCat.of K)) :=
  isoUnitOfStalk Λ K _ ((Classical.choice (nonempty_stalkFibL (A1.cpt K) (geomPtAt (specPt K))
      (IsTower.good K Λ p l hl m hΛ (𝟙 _) (geomPtAt (specPt K)) (isTower_A1 K)) (tw K Λ (l ^ m) (A1 K) 1) 2)).trans
    ((Classical.choice (nonempty_hcFibL (A1.cpt K) (geomPtAt (specPt K)) (tw K Λ (l ^ m) (A1 K) 1) 2)).trans
      (tr K Λ l hl m hΛ)))

end RamanujanPetersson.EtPBC.C3

end

end


