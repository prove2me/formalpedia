-- Prove2me | Definitions.hex_13.hex_b4.Def_QCMILowerBound_Tripartite
-- name    : QCMILowerBound_Tripartite
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:04.455047+00:00
-- url     : https://prove2.me/theorems/13b47395-ca06-540e-899d-c64c6e1d3112
-- title:
--   Tripartite registers $A\times(B\times C)$, reduced states $\rho_{AB},\rho_{BC},\rho_B$ and identity padding
-- statement:
--   The space $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ has the product basis $|a\rangle|b\rangle|c\rangle$, indexed by $A\times(B\times C)$. For an operator $\rho=\rho_{ABC}$: $\rho_{BC}=\operatorname{Tr}_A\rho$, $\rho_{AB}=\operatorname{Tr}_C\rho$, $\rho_B=\operatorname{Tr}_C\rho_{BC}$, all partial traces of the one given $\rho_{ABC}$. Operators on subsystems act on the whole space through $X_{AB}\otimes 1_C$, $1_A\otimes X_B\otimes 1_C$ and $1_A\otimes X_{BC}$ (the paper's convention, p. 2, suppresses these identities).
--
--   **Formalization Note** The partial traces are the published `WildeQIT.partialTraceLeft`/`partialTraceRight`; $\rho_{AB}$ first regroups $A\times(B\times C)$ as $(A\times B)\times C$. Index types live in `Type`.
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Section 1 (p. 2)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

open scoped Matrix Kronecker

noncomputable section

namespace QCMILowerBound

/-!
# Tripartite registers, reduced states and identity-padded embeddings

L. Zhang, J. Wu, arXiv:1403.1424v2, Section 1 (p. 2). The space `H_A ⊗ H_B ⊗ H_C` has the product
basis indexed by `A × (B × C)` (register order A, B, C; `(a, (b, c))` is the Kronecker index of
`X_A ⊗ₖ (Y_B ⊗ₖ Z_C)`). All reduced states are partial traces of the one given `ρ_ABC`
(published `WildeQIT.partialTraceLeft` / `partialTraceRight`). The paper suppresses tensor
factors of the identity (p. 2: `log ρ_AB` means `log ρ_AB ⊗ 1_C`); `padAB`, `padB`, `padBC` make
them explicit.
-/

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Regrouping `A × (B × C) ≃ (A × B) × C`. -/
def regroup (A B C : Type) : A × (B × C) ≃ (A × B) × C := (Equiv.prodAssoc A B C).symm

/-- `ρ_BC = Tr_A ρ_ABC`. -/
def margBC (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (B × C) (B × C) ℂ :=
  WildeQIT.partialTraceLeft ρ

/-- `ρ_AB = Tr_C ρ_ABC`. -/
def margAB (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × B) (A × B) ℂ :=
  WildeQIT.partialTraceRight (ρ.submatrix (regroup A B C).symm (regroup A B C).symm)

/-- `ρ_B = Tr_AC ρ_ABC = Tr_C ρ_BC`. -/
def margB (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix B B ℂ :=
  WildeQIT.partialTraceRight (margBC ρ)

/-- `X_AB ⊗ 1_C`, an operator on `A × (B × C)`. -/
def padAB (X : Matrix (A × B) (A × B) ℂ) : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  (X ⊗ₖ (1 : Matrix C C ℂ)).submatrix (regroup A B C) (regroup A B C)

/-- `1_A ⊗ X_B ⊗ 1_C`, an operator on `A × (B × C)`. -/
def padB (X : Matrix B B ℂ) : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ (X ⊗ₖ (1 : Matrix C C ℂ))

/-- `1_A ⊗ X_BC`, an operator on `A × (B × C)`. -/
def padBC (X : Matrix (B × C) (B × C) ℂ) : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ X

end QCMILowerBound


