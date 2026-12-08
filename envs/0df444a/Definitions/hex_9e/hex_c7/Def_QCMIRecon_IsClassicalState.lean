-- Prove2me | Definitions.hex_9e.hex_c7.Def_QCMIRecon_IsClassicalState
-- name    : QCMIRecon_IsClassicalState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:12.197533+00:00
-- url     : https://prove2.me/theorems/9ec7448e-0cf0-5fa8-acf8-5a145e0b63e8
-- title:
--   Classical tripartite states $\rho_{BCR}=\sum p(b,c,r)\,|b\rangle\langle b|\otimes|c\rangle\langle c|\otimes|r\rangle\langle r|$
-- statement:
--   A state $\rho_{BCR}$ is **classical** if $\rho_{BCR}=\sum_{b,c,r}p(b,c,r)\,|b\rangle\langle b|\otimes|c\rangle\langle c|\otimes|r\rangle\langle r|$ for orthonormal bases $\{|b\rangle\}$, $\{|c\rangle\}$, $\{|r\rangle\}$ of $B$, $C$, $R$ and a probability distribution $p$.
--
--   **Formalization Note** The bases are the columns of unitaries $U_B,U_C,U_R$, so the condition is $\rho=U\operatorname{diag}(p)U^\dagger$ with $U=U_B\otimes U_C\otimes U_R$. Arbitrary local bases are allowed.
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, p. 2 (classical states)

import Mathlib

open Matrix
open scoped Kronecker

namespace QCMIRecon

/-!
# Classical tripartite states

arXiv:1411.4921v4, p. 2 ("optimal at least for classical states ρ"): a state `ρ_BCR` is classical if
`ρ_BCR = Σ_{b,c,r} p(b,c,r) |b⟩⟨b| ⊗ |c⟩⟨c| ⊗ |r⟩⟨r|` for orthonormal bases `{|b⟩}`, `{|c⟩}`, `{|r⟩}`
of `B`, `C`, `R` and a probability distribution `p`.

The bases are the columns of unitaries `U_B, U_C, U_R`, so the condition reads
`ρ = U diag(p) U†` with `U = U_B ⊗ U_C ⊗ U_R`. Any local orthonormal bases are allowed.
-/

/-- `ρ_BCR` is classical: diagonal in a product of orthonormal bases of `B`, `C`, `R`, with a
probability distribution `p` on the diagonal. -/
def IsClassicalState {B C R : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ) : Prop :=
  ∃ (UB : Matrix.unitaryGroup B ℂ) (UC : Matrix.unitaryGroup C ℂ) (UR : Matrix.unitaryGroup R ℂ)
    (p : (B × C) × R → ℝ),
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
    ρ = (((UB : Matrix B B ℂ) ⊗ₖ (UC : Matrix C C ℂ)) ⊗ₖ (UR : Matrix R R ℂ)) *
        Matrix.diagonal (fun x => (p x : ℂ)) *
        ((((UB : Matrix B B ℂ) ⊗ₖ (UC : Matrix C C ℂ)) ⊗ₖ (UR : Matrix R R ℂ)))ᴴ

end QCMIRecon


