-- Prove2me | Definitions.hex_c9.hex_23.Def_AntiSymCheap_OWSG
-- name    : AntiSymCheap_OWSG
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:54.48101+00:00
-- url     : https://prove2.me/theorems/c923652b-ddaa-586f-9354-f8d724b9b993
-- title:
--   One-way state generators [MY24], pure-state output, and gapped rank-$r$ one-way state generators (Definition 17)
-- statement:
--   An OWSG is a triple of QPT algorithms (published `IsQPT` model over a gate set $G$): $\mathsf{KeyGen}(1^\lambda)$ outputs a $\kappa(\lambda)$-bit key $k$, $\mathsf{StateGen}(k)$ outputs a state $\varphi_k$ on $m(\lambda)$ qubits, and $\mathsf{Ver}(k,\varphi)$ outputs one bit ($1=\top$). It must be
--   - correct: $1-\Pr[\mathsf{Ver}(k,\varphi_k)=\top]$ is negligible;
--   - one-way: for every QPT adversary $A$ and polynomial $t$, $\Pr[\mathsf{Ver}(k',\varphi_k)=\top : k\leftarrow\mathsf{KeyGen}(1^\lambda),\ k'\leftarrow A(1^\lambda,\varphi_k^{\otimes t(\lambda)})]$ is negligible.
--
--   *Pure-state output:* every $\varphi_k$ is $|\psi_k\rangle\langle\psi_k|$ with $\|\psi_k\|=1$.
--
--   *Definition 17:* for every key, $\operatorname{rank}\varphi_k=r(\lambda)$ and every eigenvalue of $\varphi_k$ is $0$ or at least $\epsilon(\lambda)$.
--
--   **Formalization Note** The security parameter is named `secpar`, to avoid a clash with partitions. Keys have a fixed length $\kappa(\lambda)$; a QPT key generator's output length is a polynomial-time function of $\lambda$, so this loses nothing.
-- source:
--   arXiv:2610.06737v1, §5, p. 26 ([MY24]); Definition 17, p. 27

import Mathlib
import Definitions.hex_66.hex_22.Def_QIndInf_Supplement_IsQPT
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible

/-!
# One-way state generators [MY24] and gapped rank-`r` one-way state generators (Definition 17)

arXiv:2610.06737v1, §5 (pp. 26-27): "In their original definition [MY24], one-way state
generators were assumed to have a computationally efficient verification algorithm", and
Definition 17 (p. 27).

A one-way state generator is a triple of QPT algorithms `(KeyGen, StateGen, Ver)` in the
security parameter (here `secpar`, the paper's `λ`):
`k ← KeyGen(1^λ)`, `φ_k ← StateGen(k)`, `Ver(k, φ) ∈ {⊤, ⊥}`, which is
* correct: `Pr[Ver(k, φ_k) = ⊤] ≥ 1 − negl(λ)`, and
* one-way: for every QPT adversary `A` and polynomial `t`,
  `Pr[Ver(k', φ_k) = ⊤ : k ← KeyGen(1^λ), k' ← A(1^λ, φ_k^{⊗t(λ)})] ≤ negl(λ)`.

QPT algorithms are the published `QIndInf.Supplement` model (a polynomial-time classical machine
writing a quantum circuit over a fixed gate set `G`, run on the classical input; `algProb` for
classical output, `algChan` for quantum input/output). Negligible functions are the published
`PPADSIS.SubexpSIS.Negligible` (non-negative, eventually below `λ^{-c}` for every `c > 0`).
Keys are `keyLen(λ)`-bit strings and states are on `stateLen(λ)` qubits; `Ver` outputs one
qubit, `⊤` = `1`.
-/

noncomputable section

open scoped Matrix BigOperators ComplexOrder

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Complexity QiOPoQ QIndInf.Supplement PPADSIS.SubexpSIS

/-- The data of a candidate one-way state generator: the descriptions of the three algorithms,
the key length and the number of qubits of the generated state. -/
structure OWSGScheme where
  /-- `KeyGen`, run on `1^λ`. -/
  keyGen : Str
  /-- `StateGen`, run on the key. -/
  stateGen : Str
  /-- `Ver`, run on the key and the state. -/
  ver : Str
  /-- The key length. -/
  keyLen : ℕ → ℕ
  /-- The number of qubits of the generated state. -/
  stateLen : ℕ → ℕ

variable (G : GateSet)

/-- `Pr[KeyGen(1^λ) = k]`. -/
def keyProb (O : OWSGScheme) (secpar : ℕ) (k : Fin (O.keyLen secpar) → Bool) : ℝ :=
  algProb G O.keyGen (unary secpar) (List.ofFn k)

/-- `φ_k ← StateGen(k)`, a state on `stateLen(λ)` qubits. -/
def genState (O : OWSGScheme) (secpar : ℕ) (k : Fin (O.keyLen secpar) → Bool) :
    Matrix (Fin (O.stateLen secpar) → Bool) (Fin (O.stateLen secpar) → Bool) ℂ :=
  algChan G O.stateGen (List.ofFn k) 0 (O.stateLen secpar) 1

/-- `Pr[Ver(k, φ) = ⊤]`. -/
def verAccept (O : OWSGScheme) (secpar : ℕ) (k : Fin (O.keyLen secpar) → Bool)
    (φ : Matrix (Fin (O.stateLen secpar) → Bool) (Fin (O.stateLen secpar) → Bool) ℂ) : ℝ :=
  (algChan G O.ver (List.ofFn k) (O.stateLen secpar) 1 φ (fun _ => true) (fun _ => true)).re

/-- `φ^{⊗t}` on `t · m` qubits (copy `i`, qubit `b` on wire `m·i + b`). -/
def qubitPow {m : ℕ} (φ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (t : ℕ) :
    Matrix (Fin (t * m) → Bool) (Fin (t * m) → Bool) ℂ :=
  Matrix.of fun y y' => ∏ i : Fin t,
    φ (fun b => y (finProdFinEquiv (i, b))) (fun b => y' (finProdFinEquiv (i, b)))

/-- `Pr[A(1^λ, φ_k^{⊗t}) = k']` for the adversary `A`. -/
def advProb (O : OWSGScheme) (A : Str) (t secpar : ℕ) (k k' : Fin (O.keyLen secpar) → Bool) :
    ℝ :=
  (algChan G A (unary secpar) (t * O.stateLen secpar) (O.keyLen secpar)
    (qubitPow (genState G O secpar k) t) k' k').re

/-- [MY24] (p. 26): `O` is a one-way state generator (efficient `KeyGen`, `StateGen`, `Ver`;
correct; one-way against QPT adversaries with polynomially many copies). -/
def IsOWSG (O : OWSGScheme) : Prop :=
  IsQPT O.keyGen ∧ IsQPT O.stateGen ∧ IsQPT O.ver ∧
  Negligible (fun secpar => 1 - ∑ k, keyProb G O secpar k *
    verAccept G O secpar k (genState G O secpar k)) ∧
  ∀ A : Str, IsQPT A → ∀ t : Polynomial ℕ,
    Negligible (fun secpar => ∑ k, keyProb G O secpar k * ∑ k',
      advProb G O A (t.eval secpar) secpar k k' * verAccept G O secpar k' (genState G O secpar k))

/-- Pure-state output: every generated state is pure, `φ_k = |ψ_k⟩⟨ψ_k|` with `‖ψ_k‖ = 1`. -/
def IsPureOutput (O : OWSGScheme) : Prop :=
  ∀ secpar (k : Fin (O.keyLen secpar) → Bool), ∃ ψ : (Fin (O.stateLen secpar) → Bool) → ℂ,
    star ψ ⬝ᵥ ψ = 1 ∧ genState G O secpar k = Matrix.vecMulVec ψ (star ψ)

/-- Definition 17 (p. 27): for every key `k`, `ρ_k ← StateGen(k)` has rank `r(λ)` and its
smallest non-zero eigenvalue is at least `ε(λ)`. -/
def IsGappedRank (O : OWSGScheme) (r : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ secpar (k : Fin (O.keyLen secpar) → Bool),
    (genState G O secpar k).rank = r secpar ∧
      ∀ μ ∈ spectrum ℂ (genState G O secpar k), μ = 0 ∨ ((ε secpar : ℝ) : ℂ) ≤ μ

end AntiSymCheap


