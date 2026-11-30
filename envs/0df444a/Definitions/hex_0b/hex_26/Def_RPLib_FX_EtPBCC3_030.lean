-- Prove2me | Definitions.hex_0b.hex_26.Def_RPLib_FX_EtPBCC3_030
-- name    : RPLib_FX_EtPBCC3_030
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T14:12:37.657075+00:00
-- url     : https://prove2.me/theorems/0b263aed-6b83-5ce9-9ce3-1261d84af5d9
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 030
-- statement:
--   File 030 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
--   * `S4.Def_RP_EtCompact_A1HcAll`: S4-EtCompact, O8 complete: `H^*_c(A¹, Λ)` with constant coefficients
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_a8.hex_ba.Def_RPLib_FX_EtPBCC3_026
import Definitions.hex_76.hex_e1.Def_RPLib_FX_EtPBCC3_029

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 030

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
* `S4.Def_RP_EtCompact_A1HcAll`: S4-EtCompact, O8 complete: `H^*_c(A¹, Λ)` with constant coefficients
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1H0 =====
section

/-!
# S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)

* `smulEnd r F : F ⟶ F` (multiplication by `r : Λ`); its stalk maps are `r • 𝟙` (`stalk_smulEnd`).
* `exists_lift_unitSh`: if `ρ : A ⟶ B` is epi, `A ≅ Λ_X` and `B` has zero stalks off one point `x0`, every
  `ψ : Λ_X ⟶ B` lifts through `ρ` (stalk at `x0` is cyclic on `1`).
* `resC_zero_surjective`: `H^0_c(S) → H^0_c(S \ O)` is onto when `cut S F ≅ Λ_X` and `S \ O` is at most a point;
  hence `extO` is injective in degree `1` (`extO_one_injective_of`).
* `P1.hcA1_zero_eq_zero`, **`A1.hc_zero_eq_zero`**: `H^0_c(A^1, Λ) = 0` (any field).
* **`A1.hcEquivP1One`**: `H^1_c(A^1, Λ) ≃+ H^1(P^1, Λ)` (`K` algebraically closed).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Smul

end Smul

section Lift

end Lift

section Res

end Res

section P1

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

theorem P1.extO_one_injective :
    Function.Injective (extO (unitSh Λ (P1 K)) (P1.isLocallyClosed_univ K) (chartA1 K).opensRange 1) :=
  extO_one_injective_of _ _ _ (cutUnivIso _).symm (P1.infPt K) (P1.univ_diff_range_chartA1 K).subset

end P1

end RamanujanPetersson.EtCompact

end

end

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

/-- **`H^(n+3)_c(A¹, Λ) = 0`**. -/
theorem A1.hc_add_three_eq_zero (n : ℕ) (e : (A1.cpt k).Hc Λ Set.univ (unitSh Λ (A1 k)) (n + 3)) : e = 0 :=
  (A1.hcEquivP1 k Λ (n + 1)).injective (by rw [map_zero]; exact P1.H_add_three_eq_zero k l hl m hΛ n _)

end RamanujanPetersson.EtCompact.CurveHn

end

end


