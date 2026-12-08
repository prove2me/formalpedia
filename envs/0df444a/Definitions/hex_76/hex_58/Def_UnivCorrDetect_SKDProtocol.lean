-- Prove2me | Definitions.hex_76.hex_58.Def_UnivCorrDetect_SKDProtocol
-- name    : UnivCorrDetect_SKDProtocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:58.225505+00:00
-- url     : https://prove2.me/theorems/76587144-9aa2-5dd4-9d25-f36f280e1863
-- title:
--   Definition 13 — one-way secret key distillation protocol, final state and security error (85); the state $\rho'$ of Eq. (87)
-- statement:
--   Alice holds the classical register $X^n$ of $\rho_{XBE}^{\otimes n}$, $\rho_{XBE}=\sum_xp(x)|x\rangle\langle x|\otimes\rho^x_{BE}$ (Eq. (84)). A protocol on $n$ copies with $K$ key values has two parts. Alice's encoder $\mathcal E_{X\to K_AL}$ is a stochastic map sending $x^n$ to a distribution on pairs $(k_A,l)$ of a key value and a public message $l\in[|L|]$; the classical register $L$ is announced to Bob and Eve. Bob's decoder $\mathcal D_{LB\to K_B}$ is, for each $l$, a POVM $\{\Lambda^l_{k}\}_{k\in[K]}$ on $\mathcal H_B^{\otimes n}$. The final state is
--   $$\rho_{K_AK_BE^nL}=\sum_{x^n}p^n(x^n)\sum_{k_A,l}\mathcal E(x^n)(k_A,l)\,|k_A\rangle\langle k_A|\otimes\sum_{k_B}|k_B\rangle\langle k_B|\otimes\operatorname{Tr}_{B^n}[(\Lambda^l_{k_B}\otimes I)\rho^{x^n}_{B^nE^n}]\otimes|l\rangle\langle l|,$$
--   and the security error (Eq. (85)) is $\|\rho_{K_AK_BE^nL}-\Phi^K_{K_AK_B}\otimes\rho_{E^nL}\|_1$ with $\Phi^K=\frac1K\sum_i|i\rangle\langle i|\otimes|i\rangle\langle i|$ and $\rho_{E^nL}=\operatorname{Tr}_{K_AK_B}\rho_{K_AK_BE^nL}$.
--
--   For conditional distributions $Q(u|x)$, $R(t|u)$ and states $\omega^x_D$, `markovState` is $\sum_{t,u,x}R(t|u)Q(u|x)p(x)|u\rangle\langle u|_U\otimes\omega^x_D\otimes|t\rangle\langle t|_{E'}$. This is the marginal $\rho'_{UBE'}$ (for $\omega^x=\rho^x_B$) or $\rho'_{UEE'}$ (for $\omega^x=\rho^x_E$) of the state $\rho'$ of Eq. (87).
--
--   **Formalization Note.** Alice's encoder is a stochastic map and Bob's decoder a measurement. $L$ is classical because Bob and Eve both receive it. Dephasing $K_A$, $K_B$ in the computational basis fixes $\Phi^K\otimes\rho_{E^nL}$ and $\rho_{E^nL}$ and does not increase the trace norm. So every protocol with quantum key registers yields one of this form with no larger error, and existence statements are unchanged.
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Definition 13, p. 14; Eqs. (84)–(85), p. 14; Eq. (87), p. 15

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic

/-!
# One-way secret key distillation protocols (Definition 13)

arXiv:2609.29954v1, Definition 13 (p. 14), Eqs. (84)–(85).

Alice holds the classical register `X^n` of `ρ_{XBE}^{⊗n}`, `ρ_{XBE} = Σ_x p(x)|x⟩⟨x| ⊗ ρ^x_{BE}`.
Her encoder `E_{X→K_A L}` maps each string `x^n` to a probability distribution on pairs
`(k_A, l)` of a key value in `[K]` and a public message in `[numL]` (the classical register `L`,
announced to Bob and Eve). Bob's decoder `D_{LB→K_B}` measures `B^n` with a POVM `{Λ^l_{k}}_k`
depending on `l`. The final state is
`ρ_{K_AK_BE^nL} = Σ_{x^n} p^n(x^n) Σ_{k_A,l} E(x^n)(k_A,l) |k_A⟩⟨k_A| ⊗ Σ_{k_B} |k_B⟩⟨k_B| ⊗
 Tr_{B^n}[(Λ^l_{k_B} ⊗ I) ρ^{x^n}_{B^nE^n}] ⊗ |l⟩⟨l|`,
and the protocol is a `(K, ε)`-protocol when `‖ρ_{K_AK_BE^nL} − Φ^K_{K_AK_B} ⊗ ρ_{E^nL}‖₁ ≤ ε`
(Eq. (85)), `Φ^K = (1/K) Σ_i |i⟩⟨i| ⊗ |i⟩⟨i|`, `ρ_{E^nL} = Tr_{K_AK_B} ρ_{K_AK_BE^nL}`.
-/

namespace UnivCorrDetect

open Matrix
open scoped Kronecker

/-- A one-way secret key distillation protocol on `n` copies with `K` key values (Definition 13):
a stochastic encoder for Alice with public output in `[numL]` and Bob's measurement. -/
structure SKDProtocol (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (n K : ℕ) where
  /-- Size of the public classical register `L`. -/
  numL : ℕ
  /-- Alice's encoder: the probability of `(k_A, l)` given `x^n`. -/
  enc : (Fin n → X) → Fin K × Fin numL → ℝ
  enc_nonneg : ∀ x y, 0 ≤ enc x y
  enc_sum : ∀ x, ∑ y, enc x y = 1
  /-- Bob's decoder: a POVM on `B^n` with outcomes `k_B ∈ [K]` for each public message `l`. -/
  dec : Fin numL → Fin K → Matrix (Fin n → B) (Fin n → B) ℂ
  dec_povm : ∀ l, IsPOVM (dec l)

variable {X B E : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] {n K : ℕ}

/-- `ρ^{x^n}_{B^nE^n} = ρ^{x_1}_{BE} ⊗ ⋯ ⊗ ρ^{x_n}_{BE}`, with the registers grouped as
`B^n ⊗ E^n`. -/
def stateBE (ρs : X → Matrix (B × E) (B × E) ℂ) (x : Fin n → X) :
    Matrix ((Fin n → B) × (Fin n → E)) ((Fin n → B) × (Fin n → E)) ℂ :=
  Matrix.of fun i j => ∏ k, ρs (x k) (i.1 k, i.2 k) (j.1 k, j.2 k)

/-- `Tr_B[(Λ ⊗ I) ρ]` for `ρ` on `b ⊗ e`. -/
def measureFirst {b e : Type} [Fintype b] (Λ : Matrix b b ℂ) (ρ : Matrix (b × e) (b × e) ℂ) :
    Matrix e e ℂ :=
  Matrix.of fun y y' => ∑ β, ∑ β', Λ β β' * ρ (β', y) (β, y')

/-- The final state `ρ_{K_AK_BE^nL}` of the protocol applied to `ρ_{XBE}^{⊗n}`, on the registers
`(K_A × K_B) × (E^n × L)`. -/
noncomputable def SKDProtocol.finalState (prot : SKDProtocol X B n K) (p : X → ℝ)
    (ρs : X → Matrix (B × E) (B × E) ℂ) :
    Matrix ((Fin K × Fin K) × ((Fin n → E) × Fin prot.numL))
      ((Fin K × Fin K) × ((Fin n → E) × Fin prot.numL)) ℂ :=
  Matrix.of fun i j =>
    if i.1.1 = j.1.1 ∧ i.1.2 = j.1.2 ∧ i.2.2 = j.2.2 then
      ∑ x : Fin n → X, (iidProb p x : ℂ) * (prot.enc x (i.1.1, i.2.2) : ℂ) *
        measureFirst (prot.dec i.2.2 i.1.2) (stateBE ρs x) i.2.1 j.2.1
    else 0

/-- The maximally correlated state `Φ^K = (1/K) Σ_i |i⟩⟨i| ⊗ |i⟩⟨i|`. -/
noncomputable def maxCorrelated (K : ℕ) : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 ∧ i.1 = j.1 then 1 / (K : ℂ) else 0

/-- The security error `‖ρ_{K_AK_BE^nL} − Φ^K ⊗ ρ_{E^nL}‖₁` of Eq. (85). -/
noncomputable def SKDProtocol.error (prot : SKDProtocol X B n K) (p : X → ℝ)
    (ρs : X → Matrix (B × E) (B × E) ℂ) : ℝ :=
  traceNorm (prot.finalState p ρs -
    maxCorrelated K ⊗ₖ QAlgorithms.traceLeft (prot.finalState p ρs))

/-- The state `ρ'_{UDE'}` of Eq. (87) restricted to `U`, one quantum system `D` (`B` or `E`) and
the classical copy `E'` of `T`:
`Σ_{t,u,x} R(t|u) Q(u|x) p(x) |u⟩⟨u|_U ⊗ ω^x_D ⊗ |t⟩⟨t|_{E'}`, on the registers `(U × D) × T`.
With `ω^x = Tr_E ρ^x_{BE}` it is `ρ'_{UBE'}`, with `ω^x = Tr_B ρ^x_{BE}` it is `ρ'_{UEE'}`. -/
noncomputable def markovState {U T D : Type} [Fintype U] [DecidableEq U] [Fintype T]
    [DecidableEq T] (p : X → ℝ) (Q : X → U → ℝ) (Rc : U → T → ℝ) (ωs : X → Matrix D D ℂ) :
    Matrix ((U × D) × T) ((U × D) × T) ℂ :=
  Matrix.of fun i j =>
    if i.1.1 = j.1.1 ∧ i.2 = j.2 then
      ∑ x, (Rc i.1.1 i.2 : ℂ) * (Q x i.1.1 : ℂ) * (p x : ℂ) * ωs x i.1.2 j.1.2
    else 0

end UnivCorrDetect


