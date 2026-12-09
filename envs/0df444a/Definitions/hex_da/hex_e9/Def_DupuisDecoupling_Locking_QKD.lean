-- Prove2me | Definitions.hex_da.hex_e9.Def_DupuisDecoupling_Locking_QKD
-- name    : DupuisDecoupling_Locking_QKD
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:03.625312+00:00
-- url     : https://prove2.me/theorems/dae965f1-eee4-5d48-80a2-ee5d14b5d816
-- title:
--   The protocols $P$ and $P'$ of §6.2.1: truly secure $\sigma^{SE}$, the locked state $\lambda_s=\operatorname{Tr}_K[U\cdot|e(s)\rangle\langle e(s)|]$ and the final state $\rho^{CES}$
-- statement:
--   $S$ is the register of $n$-bit strings $s\in\{0,1\}^n$ and $E$ is Eve's system.
--
--   * $P$ is **truly secure** with parameter $\varepsilon$ (p. 99) if the final state $\sigma^{SE}$ is a density operator with $\|\sigma^{SE}-\pi^S\otimes\sigma^E\|_1\le\varepsilon$, where $\sigma^E=\operatorname{Tr}_S\sigma^{SE}$.
--   * $P'$ splits $s$ into a key part $s_k$ and the rest $s_c$ through a bijection $e:\{0,1\}^n\to C\times K$, $e(s)=(s_c,s_k)$. It sends Eve the register $C$ holding the locked version of $s_c$ under the key $s_k$, $\lambda_s=\operatorname{Tr}_K[U\cdot|e(s)\rangle\langle e(s)|]$ for a unitary $U^{CK}$ (the scheme of §6.1 with $\psi_s=|e(s)\rangle$).
--   * The map $\mathcal C^{S\to CS}$ (p. 100) reads $s$, prepares $\lambda_s$ in $C$ and keeps $s$: $\mathcal C(X)=\sum_s\langle s|X|s\rangle\,\lambda_s\otimes|s\rangle\langle s|$. The state at the end of $P'$ is $\rho^{CES}=(\mathcal C\otimes I^E)(\sigma^{SE})=\sum_s\lambda_s\otimes\langle s|\sigma^{SE}|s\rangle\otimes|s\rangle\langle s|$, an operator on $(C\otimes E)\otimes S$.
--
--   **Formalization Note** $S$ is `Fin n → Bool`. The key length of p. 99 is not fixed in the definition: $e$ is any bijection onto $C\times K$, and the locking property of $U$ is a hypothesis of Theorem 6.7.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Section 6.2.1, pp. 98-99; proof of Theorem 6.7, p. 100

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c0.hex_4a.Def_DupuisDecoupling_Locking_Basic

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-!
# The protocols `P` and `P′` of §6.2.1

Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, §6.2.1,
pp. 98–99, and the proof of Theorem 6.7, p. 100.

* `P` is a QKD protocol after which Alice and Bob share an `n`-bit string `s` and Eve holds a
  register `E`; it is **truly secure** with parameter `ε` when the joint state `σ^{SE}` satisfies
  `‖σ^{SE} − π^S ⊗ σ^E‖₁ ⩽ ε` (p. 99).
* `P′` runs `P`, splits `s` into a key part `s_k` and the rest `s_c`, and sends Eve a register `C`
  holding `s_c` locked with key `s_k`. With the locking scheme of §6.1 the split is a bijection
  `e : {0,1}^n ≃ C × K`, `e(s) = (s_c, s_k)`, and the locked version of `s_c` under key `s_k` is
  `λ_s = Tr_K[U · |s_c, s_k⟩⟨s_c, s_k|]` (the state `Tr_K[U · ψ_m]` of p. 92 with
  `ψ_s = |e(s)⟩`).
* The map `𝒞^{S→CS}` of p. 100 reads the classical string in `S`, prepares `λ_s` in `C` and
  leaves `S` unchanged: `𝒞(X) = Σ_s ⟨s|X|s⟩ λ_s ⊗ |s⟩⟨s|`. The state at the end of `P′` is
  `ρ^{CES} = (𝒞 ⊗ I^E)(σ^{SE}) = Σ_s λ_s ⊗ ⟨s|σ^{SE}|s⟩ ⊗ |s⟩⟨s|`, an operator on
  `(C ⊗ E) ⊗ S`.
-/

/-- The `n`-bit strings, the classical register `S` of §6.2. -/
abbrev BitString (n : ℕ) := Fin n → Bool

/-- The computational basis vector `|j⟩` of `ℂ^A`. -/
def basisVec {A : Type} [DecidableEq A] (j : A) : A → ℂ :=
  Pi.single j 1

/-- The locked version of `s_c` under the key `s_k`, `(s_c, s_k) = e(s)`:
`λ_s = Tr_K[U · |e(s)⟩⟨e(s)|]` (§6.1, p. 92; §6.2.1, p. 99). -/
def lockedState {S C K : Type} [Fintype C] [Fintype K] [DecidableEq C] [DecidableEq K]
    (U : Matrix (C × K) (C × K) ℂ) (e : S ≃ C × K) (s : S) : Matrix C C ℂ :=
  QFairEx.ptraceRight (U * DupuisDecoupling.Decoupling.proj (basisVec (e s)) * Uᴴ)

/-- The block `⟨s|σ^{SE}|s⟩`, an operator on `E`. -/
def sBlock {S E : Type} (σ : Matrix (S × E) (S × E) ℂ) (s : S) : Matrix E E ℂ :=
  Matrix.of fun a b => σ (s, a) (s, b)

/-- The state at the end of `P′` (Theorem 6.7, p. 99; proof, p. 100):
`ρ^{CES} = (𝒞^{S→CS} ⊗ I^E)(σ^{SE}) = Σ_s λ_s ⊗ ⟨s|σ^{SE}|s⟩ ⊗ |s⟩⟨s|`, on `(C ⊗ E) ⊗ S`. -/
def endStateP' {S C K E : Type} [Fintype S] [DecidableEq S] [Fintype C] [Fintype K]
    [DecidableEq C] [DecidableEq K] (U : Matrix (C × K) (C × K) ℂ) (e : S ≃ C × K)
    (σ : Matrix (S × E) (S × E) ℂ) : Matrix ((C × E) × S) ((C × E) × S) ℂ :=
  ∑ s, (lockedState U e s ⊗ₖ sBlock σ s) ⊗ₖ Matrix.single s s (1 : ℂ)

/-- `P` is **truly secure** with parameter `ε` (p. 99): the final state `σ^{SE}` of the string and
Eve's register is a density operator with `‖σ^{SE} − π^S ⊗ σ^E‖₁ ⩽ ε`, `σ^E = Tr_S σ^{SE}`. -/
def IsTrulySecure {S E : Type} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (ε : ℝ) (σ : Matrix (S × E) (S × E) ℂ) : Prop :=
  IsDensity σ ∧ WildeQIT.traceNorm (σ - DupuisDecoupling.Decoupling.maxMixed S ⊗ₖ QFairEx.ptraceLeft σ) ≤ ε

end DupuisDecoupling.Locking


