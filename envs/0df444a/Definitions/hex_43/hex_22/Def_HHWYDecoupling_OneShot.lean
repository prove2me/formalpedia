-- Prove2me | Definitions.hex_43.hex_22.Def_HHWYDecoupling_OneShot
-- name    : HHWYDecoupling_OneShot
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:32.96104+00:00
-- url     : https://prove2.me/theorems/4322f9ec-e2ed-5637-a054-af82846c3bcc
-- title:
--   The one-shot random code: flip $F^A$, projected flip $F_R$, $V=\sqrt{D/d}\,PU$, $|\psi\rangle^{RBE}$, $\psi^{RE}$ and $\phi^{AE}$
-- statement:
--   Let $A=\mathbb C^D$, $|\phi\rangle^{AA'}$ a vector, $V_{\mathcal N}:A'\to B\otimes E$ an isometry and $P$ the projection onto a subspace $R\subseteq A$ of dimension $d$.
--
--   - The **flip** $F^A$ on $A\otimes A$: $F|i\rangle|j\rangle=|j\rangle|i\rangle$; the **projected flip** $F_R=(P\otimes P)F^A(P\otimes P)$.
--   - For a unitary $U$ on $A$: $V=\sqrt{D/d}\,PU$ and the unnormalized $|\psi\rangle^{RBE}=(V\otimes V_{\mathcal N})|\phi\rangle^{AA'}$.
--   - $\psi^{RE}=\mathrm{Tr}_B|\psi\rangle\langle\psi|^{RBE}$ (unnormalized).
--   - $\phi^{AE}=\mathrm{Tr}_B\,\phi^{ABE}$ with $|\phi\rangle^{ABE}=(1^A\otimes V_{\mathcal N})|\phi\rangle^{AA'}$.
--
--   **Formalization Note.** $R$ stays inside $A$: operators on $R$ and on $R\otimes E$ are operators on $A$ and on $A\otimes E$ supported there, and $\pi^R=P/d$ in the theorems. The trace norms are unchanged by this embedding.
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Sec. 2, pp. 4–5

import Mathlib
import Definitions.hex_f8.hex_97.Def_HHWYDecoupling_Channel

open Matrix
open scoped Kronecker

namespace HHWYDecoupling

/-!
# The one-shot random code (Sec. 2)

Hayden, Horodecki, Winter, Yard, *A decoupling approach to the quantum capacity*,
arXiv:quant-ph/0702005v2, Sec. 2, pp. 4–5.

`A = ℂ^D` (`Fin D`), `|ϕ⟩^{AA′}` a vector on `A ⊗ A′`, `V_N : A′ → B ⊗ E` a Stinespring
isometry, `P` the projection onto a subspace `R ⊆ A` of dimension `d`, `U` a unitary on `A`.
The subspace `R` is kept inside `A`: operators on `R` (and on `R ⊗ E`) are operators on `A`
(on `A ⊗ E`) supported in `R` (in `R ⊗ E`); `π^R = P / d`.
-/

/-- The flip (swap) operator `F^A` on two copies of `A` (p. 5): `F |i⟩|j⟩ = |j⟩|i⟩`. -/
def swapOp (α : Type) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- The projected flip `F_R = (P ⊗ P) F^A (P ⊗ P)` (p. 5). -/
def projSwap {α : Type} [Fintype α] [DecidableEq α] (P : Matrix α α ℂ) :
    Matrix (α × α) (α × α) ℂ :=
  (P ⊗ₖ P) * swapOp α * (P ⊗ₖ P)

/-- The random matrix `V = √(D/d) P U` (p. 4). -/
noncomputable def oneShotOp {D : ℕ} (d : ℕ) (P U : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  ((Real.sqrt ((D : ℝ) / d) : ℝ) : ℂ) • (P * U)

/-- The random unnormalized pure state `|ψ⟩^{RBE} = V_N |ψ⟩^{RA′} = (V ⊗ V_N)|ϕ⟩^{AA′}` (p. 4). -/
noncomputable def oneShotState {D : ℕ} {α' β ε : Type} [Fintype α']
    (ϕ : Fin D × α' → ℂ) (VN : Matrix (β × ε) α' ℂ) (d : ℕ) (P U : Matrix (Fin D) (Fin D) ℂ) :
    Fin D × (β × ε) → ℂ :=
  (oneShotOp d P U ⊗ₖ VN) *ᵥ ϕ

/-- Its `RE` marginal `ψ^{RE} = Tr_B ψ^{RBE}` (unnormalized), an operator on `A ⊗ E` supported in
`R ⊗ E`. -/
noncomputable def oneShotRE {D : ℕ} {α' β ε : Type} [Fintype α'] [Fintype β]
    (ϕ : Fin D × α' → ℂ) (VN : Matrix (β × ε) α' ℂ) (d : ℕ) (P U : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D × ε) (Fin D × ε) ℂ :=
  traceMid (ketbra (oneShotState ϕ VN d P U))

/-- `ϕ^{AE} = Tr_B ϕ^{ABE}` for `|ϕ⟩^{ABE} = (1^A ⊗ V_N)|ϕ⟩^{AA′}` (pp. 4–5). -/
def phiAE {α α' β ε : Type} [Fintype α] [Fintype α'] [Fintype β] [DecidableEq α]
    (ϕ : α × α' → ℂ) (VN : Matrix (β × ε) α' ℂ) : Matrix (α × ε) (α × ε) ℂ :=
  traceMid (ketbra (((1 : Matrix α α ℂ) ⊗ₖ VN) *ᵥ ϕ))

end HHWYDecoupling


