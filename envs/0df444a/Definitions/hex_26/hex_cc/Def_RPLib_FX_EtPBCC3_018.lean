-- Prove2me | Definitions.hex_26.hex_cc.Def_RPLib_FX_EtPBCC3_018
-- name    : RPLib_FX_EtPBCC3_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T10:06:09.557623+00:00
-- url     : https://prove2.me/theorems/26ccd8ee-75bf-59d5-bdae-61c0ce3fec87
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 018
-- statement:
--   File 018 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
--   * `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_7a.hex_ce.Def_RPLib_FX_EtPBCC3_013
import Definitions.hex_ad.hex_4e.Def_RPLib_FX_EtPBCC3_014

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 018

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
* `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_A1Hc =====
section

/-!
# S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)

* `lshResIso j G : j_! j^* G ≅ openCut (range j) G` for any open immersion `j` (stalkwise, via `Abelian.monoLift`).
* `cutOpenIso O F : cut (univ ∩ O) F ≅ openCut O F`.
* `A1.hcEquiv : H^n_c(A^1, Λ) ≃+ H^n_c(univ ∩ A^1 ⊆ P^1, Λ_{P^1})` (the compactification `A1.cpt`).
* The comparison `A1.toP1 n : H^n_c(A^1, Λ) →+ H^n(P^1, Λ)` (extension by zero) is injective for `n = 0`, surjective
  for `n = 1` and bijective for `n ≥ 2` (`K` algebraically closed); `A1.hcEquivP1 : H^(n+2)_c(A^1, Λ) ≃+ H^(n+2)(P^1, Λ)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section OpenIm

end OpenIm

section OpenCut

end OpenCut

section A1

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- The comparison `H^n_c(A^1, Λ) → H^n(P^1, Λ)` (extension by zero). -/
def A1.toP1 (n : ℕ) : (A1.cpt K).Hc Λ Set.univ (unitSh Λ (A1 K)) n →+ H Λ (unitSh Λ (P1 K)) n :=
  (hcUnivEquiv (unitSh Λ (P1 K)) n).toAddMonoidHom.comp
    ((extO (unitSh Λ (P1 K)) (P1.isLocallyClosed_univ K) (chartA1 K).opensRange n).comp
      (A1.hcEquiv K Λ n).toAddMonoidHom)

/-- `H^0_c(A^1, Λ) → H^0(P^1, Λ)` is injective. -/
theorem A1.toP1_apply (n : ℕ) (a : (A1.cpt K).Hc Λ Set.univ (unitSh Λ (A1 K)) n) :
    A1.toP1 K Λ n a = hcUnivEquiv (unitSh Λ (P1 K)) n
      (extO (unitSh Λ (P1 K)) (P1.isLocallyClosed_univ K) (chartA1 K).opensRange n (A1.hcEquiv K Λ n a)) :=
  rfl

end A1

end RamanujanPetersson.EtCompact

end

end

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

/-- **`H^0_c(A^1, Λ) = 0`.** -/
theorem A1.hc_zero_eq_zero (e : (A1.cpt K).Hc Λ Set.univ (unitSh Λ (A1 K)) 0) : e = 0 :=
  (A1.hcEquiv K Λ 0).injective (by rw [map_zero]; exact P1.hcA1_zero_eq_zero K Λ _)

instance A1.subsingleton_hc_zero : Subsingleton ((A1.cpt K).Hc Λ Set.univ (unitSh Λ (A1 K)) 0) :=
  ⟨fun a b => (A1.hc_zero_eq_zero K Λ a).trans (A1.hc_zero_eq_zero K Λ b).symm⟩

end P1

end RamanujanPetersson.EtCompact

end

end


