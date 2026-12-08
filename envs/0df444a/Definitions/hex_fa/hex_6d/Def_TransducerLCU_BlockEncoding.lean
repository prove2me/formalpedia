-- Prove2me | Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
-- name    : TransducerLCU_BlockEncoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:07.77291+00:00
-- url     : https://prove2.me/theorems/fa6d2eff-99f3-53d5-93a6-e03b54772556
-- title:
--   Block-encodings (Definition 2.2), Hermitian block-encodings and $\ell(x)=\max\{1,\log x\}$
-- statement:
--   A unitary $U$ on $\mathrm{ancilla}\otimes\mathrm{system}$ (ancilla register first) is an $(\alpha,a,\epsilon)$-**block-encoding** of $A$ if $\alpha\ge0$ and $\|A-\alpha(\langle0^a|\otimes I)U(|0^a\rangle\otimes I)\|\le\epsilon$ (Definition 2.2, Eq. (6)). The ancilla register is any finite set of basis states with a distinguished state $|0\rangle$ ($a$ qubits is $2^a$ states).
--
--   A **Hermitian block-encoding** of $H$ is a Hermitian unitary $V$ with $(\langle0|\otimes I)V(|0\rangle\otimes I)=H$ exactly (Section 2.1).
--
--   $\ell(x)=\max\{1,\log x\}$ is the logarithm used in every complexity bound of the mission.
-- source:
--   arXiv:2609.40073v1, Definition 2.2, Eqs. (6)-(7), p. 11; Section 2.1, p. 10

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace TransducerLCU

/-!
# Block-encodings and Hermitian block-encodings; the logarithm `ℓ`

arXiv:2609.40073v1, Definition 2.2, Eqs. (6)–(7), p. 11; Hermitian block-encodings, Section 2.1,
p. 10.

A unitary `U` on `ancilla ⊗ system` (ancilla register first) is an `(α, a, ϵ)`-**block-encoding** of
`A` when `‖A − α (⟨0^a| ⊗ I) U (|0^a⟩ ⊗ I)‖ ≤ ϵ` (Eq. (6)), with `α, ϵ ≥ 0`. Registers are finite
index types: the ancilla register is any finite type `Anc` with a distinguished basis state
`a0 = |0^a⟩` (`a` qubits is `Anc = Fin (2^a)`), the system any finite type. The block
`(⟨0| ⊗ I) U (|0⟩ ⊗ I)` is `blockOf U a0`. Norms are spectral norms.

A **Hermitian block-encoding** of `H` is a Hermitian unitary `V` whose block is `H` exactly.

`ell x = max {1, log x}` is the logarithm used in every complexity bound of the mission
(natural logarithm; the base only changes constants).
-/

/-- The block `(⟨a0| ⊗ I) U (|a0⟩ ⊗ I)` of an operator on `Anc × Sys`. -/
def blockOf {Anc Sys : Type} (U : Matrix (Anc × Sys) (Anc × Sys) ℂ) (a0 : Anc) :
    Matrix Sys Sys ℂ :=
  fun i j => U (a0, i) (a0, j)

/-- `U` is an `(α, ·, ϵ)`-block-encoding of `A` with ancilla zero state `a0` (Definition 2.2):
`U` is unitary, `α ≥ 0`, and `‖A − α · blockOf U a0‖ ≤ ϵ`. -/
def IsBlockEncoding {Anc Sys : Type} [Fintype Anc] [DecidableEq Anc] [Fintype Sys]
    [DecidableEq Sys] (α ϵ : ℝ) (U : Matrix (Anc × Sys) (Anc × Sys) ℂ) (a0 : Anc)
    (A : Matrix Sys Sys ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Anc × Sys) ℂ ∧ 0 ≤ α ∧ ‖A - (α : ℂ) • blockOf U a0‖ ≤ ϵ

/-- `V` is a Hermitian block-encoding of `H` (Section 2.1): `V` is a Hermitian unitary and its block
is exactly `H`. -/
def IsHermitianBlockEncoding {Anc Sys : Type} [Fintype Anc] [DecidableEq Anc] [Fintype Sys]
    [DecidableEq Sys] (V : Matrix (Anc × Sys) (Anc × Sys) ℂ) (a0 : Anc)
    (H : Matrix Sys Sys ℂ) : Prop :=
  V ∈ Matrix.unitaryGroup (Anc × Sys) ℂ ∧ Vᴴ = V ∧ blockOf V a0 = H

/-- `ℓ(x) = max {1, log x}`, the logarithm in every complexity bound. -/
def ell (x : ℝ) : ℝ := max 1 (Real.log x)

end TransducerLCU


