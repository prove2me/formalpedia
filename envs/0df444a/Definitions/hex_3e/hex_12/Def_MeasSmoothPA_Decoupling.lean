-- Prove2me | Definitions.hex_3e.hex_12.Def_MeasSmoothPA_Decoupling
-- name    : MeasSmoothPA_Decoupling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:41.400583+00:00
-- url     : https://prove2.me/theorems/3e128a82-16a2-50cc-99b4-93f2b4973eb7
-- title:
--   Unitary 2-designs (117), the unitary channel $\mathcal U_A$ and the partial trace $\operatorname{Tr}_{A_2}$
-- statement:
--   A probability distribution $\nu$ on the set of all unitary operators of a system $A$ is a **unitary 2-design** (117) if for every operator $M$ on $A^{\otimes2}$
--   $$\mathbb E_{U_A\sim\nu}\big[U_A^{\otimes2}M(U_A^\dagger)^{\otimes2}\big]=\mathbb E_{U_A\sim\mu_{\rm Haar}}\big[U_A^{\otimes2}M(U_A^\dagger)^{\otimes2}\big].$$
--   $\mathcal U_A(X_{AE})=(U_A\otimes\mathbb 1_E)X_{AE}(U_A^\dagger\otimes\mathbb 1_E)$, and for $A=A_1A_2$, $\operatorname{Tr}_{A_2}$ is the partial trace over $A_2$.
--
--   **Formalization Note** $\nu$ is any Borel probability measure on `Matrix.unitaryGroup A ℂ` (finitely supported or not) and the equality is required entry by entry; every entry of $U\mapsto U^{\otimes2}M(U^\dagger)^{\otimes2}$ is continuous on the compact group, hence integrable for every finite Borel measure. The Haar measure is the published normalized Haar probability measure `QAdvFew.PoQOracle.Supplement.haarU A`.
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Section IV.3, Eq. (117) and the definition of 𝒰_A, p. 32

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace MeasSmoothPA

/-!
# Unitary 2-designs, the unitary channel `𝒰_A` and the partial trace `Tr_{A_2}`

Regula and Tomamichel, arXiv:2603.04493v5, Section IV.3, p. 32 (Eq. (117) and the definition of
`𝒰_A`).

* A **unitary 2-design** on `A` is a probability distribution `ν` on the unitary group of `A` with
  `𝔼_{U∼ν}[U^{⊗2} M (U†)^{⊗2}] = 𝔼_{U∼Haar}[U^{⊗2} M (U†)^{⊗2}]` for every operator `M` on `A^{⊗2}`
  (117). Here `ν` is any Borel probability measure on `Matrix.unitaryGroup A ℂ` (finitely supported
  or not), the equality is entrywise, and the Haar measure is the published normalized Haar
  probability measure `QAdvFew.PoQOracle.Supplement.haarU A`. Every entry of
  `U ↦ U^{⊗2} M (U†)^{⊗2}` is continuous on the compact group, hence integrable for every finite Borel
  measure, so the integrals are genuine.
* `unitaryAct U X_AE = 𝒰_A(X_AE) = (U_A ⊗ 𝟙_E) X_AE (U_A† ⊗ 𝟙_E)`.
* `ptraceA2 X = Tr_{A_2} X` for `A = A_1 A_2` (indexed by `A_1 × A_2`), keeping `A_1 E`.
-/

/-- `𝒰_A(X_AE) = (U_A ⊗ 𝟙_E) X_AE (U_A† ⊗ 𝟙_E)` (p. 32). -/
def unitaryAct {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (U : Matrix A A ℂ) (X : Matrix (A × E) (A × E) ℂ) : Matrix (A × E) (A × E) ℂ :=
  (U ⊗ₖ (1 : Matrix E E ℂ)) * X * (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ

/-- The partial trace `Tr_{A_2}` on `A_1 A_2 E`, with entries `Σ_k X_{((a,k),e),((a',k),e')}`. -/
def ptraceA2 {A₁ A₂ E : Type*} [Fintype A₂]
    (X : Matrix ((A₁ × A₂) × E) ((A₁ × A₂) × E) ℂ) : Matrix (A₁ × E) (A₁ × E) ℂ :=
  fun a b => ∑ k, X ((a.1, k), a.2) ((b.1, k), b.2)

/-- The second-moment operator `U^{⊗2} M (U†)^{⊗2}` on `A ⊗ A`. -/
def twirl2 {A : Type*} [Fintype A] [DecidableEq A] (U : Matrix A A ℂ)
    (M : Matrix (A × A) (A × A) ℂ) : Matrix (A × A) (A × A) ℂ :=
  (U ⊗ₖ U) * M * (U ⊗ₖ U)ᴴ

/-- A **unitary 2-design** on `A` (117): a probability measure `ν` on the unitary group of `A`
whose second moments equal those of the Haar measure, entrywise for every operator `M` on
`A ⊗ A`. -/
def IsUnitaryTwoDesign {A : Type} [Fintype A] [DecidableEq A]
    (ν : Measure (Matrix.unitaryGroup A ℂ)) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ (M : Matrix (A × A) (A × A) ℂ) (i j : A × A),
      ∫ U, twirl2 (U : Matrix A A ℂ) M i j ∂ν =
        ∫ U, twirl2 (U : Matrix A A ℂ) M i j ∂(QAdvFew.PoQOracle.Supplement.haarU A)

end MeasSmoothPA


