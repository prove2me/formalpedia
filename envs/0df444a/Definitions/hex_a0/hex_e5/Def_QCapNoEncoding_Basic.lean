-- Prove2me | Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
-- name    : QCapNoEncoding_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:37:48.172643+00:00
-- url     : https://prove2.me/theorems/a0e55757-2fb3-51cc-a7f4-f0ab03db7123
-- title:
--   Pure states, $\langle\psi|\rho|\psi\rangle$, $|\langle\psi|\varphi\rangle|^2$, binary entropy $H_2$ in bits, $\lambda_{\max}$, and the erasure channel $\chi_p$
-- statement:
--   Finite-dimensional Hilbert spaces are $\mathbb C^n$ for finite types $n$; a bipartite space $H_A\otimes H_B$ is $\mathbb C^{\alpha\times\beta}$, with $\operatorname{Tr}_A$ and $\operatorname{Tr}_B$ the partial traces over the first and second factor.
--
--   * A **pure state** is a unit vector $\psi$ ($\langle\psi|\psi\rangle=1$), and $|\psi\rangle\langle\psi|$ is its projector.
--   * $\langle\psi|\rho|\psi\rangle$ (its real part) is the **fidelity of $\rho$ relative to the pure state $\psi$** (the squared-overlap convention of Eq. (14)); $|\langle\psi|\varphi\rangle|^2$ is the squared overlap of two vectors.
--   * The **binary entropy in bits** is $H_2(x)=-x\log_2x-(1-x)\log_2(1-x)$ with $0\log0=0$ (p. 3).
--   * $\lambda_{\max}(\rho)$ is the largest eigenvalue of a Hermitian operator $\rho$.
--   * The **quantum erasure channel** with erasure probability $p$ (p. 13) maps operators on $\mathbb C^2$ to operators on $\mathbb C^3$:
--   $$\chi_p(X)=(1-p)\,\iota X\iota^\dagger+p\operatorname{tr}(X)\,|3\rangle\langle3|,$$
--   where $\iota$ embeds the qubit onto $\operatorname{span}\{|1\rangle,|2\rangle\}$ and $|3\rangle$ is orthogonal to it. On a density operator this is the paper's $(1-p)\rho+p|3\rangle\langle3|$.
--
--   **Formalization Note.** The basis vectors $|1\rangle,|2\rangle,|3\rangle$ are the indices $0,1,2$ of `Fin 3`. The erasure channel is written as the linear extension (with $\operatorname{tr}X$) of the paper's formula on states; for $p\in[0,1]$ it has Kraus operators $\sqrt{1-p}\,\iota$ and $\sqrt p\,|3\rangle\langle k|$. The entropy, partial traces, tensor products, entanglement fidelity and coherent information are the published `BNSNoisyChannel.Operations` definitions.
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Sec. I, pp. 2–3 (purification, H2), Eq. (14), p. 7; Sec. III, p. 13 (erasure channel)

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-!
# Pure states, fidelity with a pure state, binary entropy in bits, the largest eigenvalue, and the
# quantum erasure channel

Barnum, Smolin, Terhal, *The quantum capacity is properly defined without encodings*,
arXiv:quant-ph/9711032v2: Sec. I (pp. 2–3, purification, Eq. (14) and the binary entropy `H2`),
Sec. II (pp. 6–11), Sec. III (p. 13, the erasure channel).

Finite-dimensional Hilbert spaces are `ℂ^n` for finite types `n`; vectors are `n → ℂ`, operators
are `Matrix n n ℂ`. A bipartite space `H_A ⊗ H_B` is `ℂ^(α × β)`; `Tr_A` is
`BNSNoisyChannel.ptraceLeft` (sums over the first factor) and `Tr_B` is
`BNSNoisyChannel.ptraceRight`. Entropy `S` is `BNSNoisyChannel.entropy` (bits).

* A **pure state** is a unit vector `ψ` (`⟨ψ|ψ⟩ = 1`); `|ψ⟩⟨ψ|` is `proj ψ`.
* `⟨ψ|ρ|ψ⟩` is `expect ψ ρ` (real part; real for Hermitian `ρ`): the fidelity of `ρ` relative to
  the pure state `ψ` (squared-overlap convention, Eq. (14)).
* `|⟨ψ|φ⟩|²` is `overlapSq ψ φ`.
* `H2(x) = −x log₂ x − (1 − x) log₂ (1 − x)` (with `0 log 0 = 0`) is `binEntropy2 x`.
* `λ_max(ρ)` of a Hermitian `ρ` is the largest of its eigenvalues.
* The **quantum erasure channel** `χ_p : L(ℂ²) → L(ℂ³)`, `ρ ↦ (1 − p) ρ + p |3⟩⟨3|` with the qubit
  in `span{|1⟩, |2⟩}` and `|3⟩` orthogonal to it (p. 13). Basis vectors `|1⟩, |2⟩, |3⟩` are the
  indices `0, 1, 2` of `Fin 3`. On a general operator `X` the map is the linear extension
  `X ↦ (1 − p) ι X ι† + p tr(X) |3⟩⟨3|`, which agrees with the paper's formula on density operators.
-/

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A unit vector: `⟨ψ|ψ⟩ = 1`. -/
def IsUnitVec (ψ : n → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1

/-- The projector `|ψ⟩⟨ψ|`. -/
def proj (ψ : n → ℂ) : Matrix n n ℂ :=
  vecMulVec ψ (star ψ)

/-- `⟨ψ|ρ|ψ⟩` (real part), the fidelity of `ρ` relative to the pure state `ψ` (Eq. (14)). -/
noncomputable def expect (ψ : n → ℂ) (ρ : Matrix n n ℂ) : ℝ :=
  (star ψ ⬝ᵥ (ρ *ᵥ ψ)).re

/-- The squared overlap `|⟨ψ|φ⟩|²` of two vectors. -/
noncomputable def overlapSq (ψ φ : n → ℂ) : ℝ :=
  Complex.normSq (star ψ ⬝ᵥ φ)

/-- The binary entropy in bits, `H2(x) = −x log₂ x − (1 − x) log₂ (1 − x)` (p. 3), with
`0 log 0 = 0` (Mathlib's `Real.binEntropy` is in nats). -/
noncomputable def binEntropy2 (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- The largest eigenvalue `λ_max` of a Hermitian operator (on a nonempty index type). -/
noncomputable def lambdaMax {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) : ℝ :=
  ⨆ i, hρ.eigenvalues i

/-- The embedding `ι : ℂ² → ℂ³` of the qubit onto `span{|1⟩, |2⟩}` (indices `0, 1`). -/
def erasureEmbed : Matrix (Fin 3) (Fin 2) ℂ :=
  fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Sec. III, p. 13: the **quantum erasure channel** with erasure probability `p`,
`χ_p(X) = (1 − p) ι X ι† + p tr(X) |3⟩⟨3|`, the erasure flag `|3⟩` being index `2` of `Fin 3`.
On a density operator `ρ` this is the paper's `(1 − p) ρ + p |3⟩⟨3|`. For `p ∈ [0, 1]` it is
trace-preserving and completely positive, with Kraus operators `√(1 − p) ι` and `√p |3⟩⟨k|`
(`k = 1, 2`). -/
noncomputable def erasureChannel (p : ℝ) : Op (Fin 2) (Fin 3) :=
  fun X => ((1 - p : ℝ) : ℂ) • (erasureEmbed * X * erasureEmbedᴴ) +
    ((p : ℝ) : ℂ) • (Matrix.trace X • Matrix.single (2 : Fin 3) (2 : Fin 3) (1 : ℂ))

end QCapNoEncoding


