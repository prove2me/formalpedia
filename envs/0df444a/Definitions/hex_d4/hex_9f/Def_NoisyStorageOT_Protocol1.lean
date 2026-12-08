-- Prove2me | Definitions.hex_d4.hex_9f.Def_NoisyStorageOT_Protocol1
-- name    : NoisyStorageOT_Protocol1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:04.519305+00:00
-- url     : https://prove2.me/theorems/d49f66c4-a28c-566c-b5e2-f0179c615a0c
-- title:
--   Protocol 1: individual-storage attacks, the choice bit $C'$, $\Delta_{\max}$ and $\delta_{sec}=d(S_{\bar C'}|S_{C'}C'\rho_B)$
-- statement:
--   Fix $n,\ell$, a class $\mathcal F$ of functions $\{0,1\}^n\to\{0,1\}^\ell$, and an individual-storage attack $S=\bigotimes_{i=1}^nS_i$. Each $S_i:\mathbb C^2\to\mathbb C^{d_i}$ is a quantum channel: Bob's error-free initial partial measurement followed by the storage noise.
--
--   1. $I_b(\theta)=\{i:\theta_i=b\}$. The hash for basis $b$ is $F_b$, one of $(F_+,F_\times)$.
--   2. **$C'$ (p. 4).** $C'=+$ if $\prod_iP_g(X_i|S_i(\sigma_+))\ge\prod_iP_g(X_i|S_i(\sigma_\times))$, and $C'=\times$ otherwise. $\bar C'$ is the other basis.
--   3. $\Delta_{\max}=\max_i\Delta(S_i)$.
--   4. **Security state.** $X\in\{0,1\}^n$, $\Theta\in\{+,\times\}^n$ and $F_+,F_\times\in\mathcal F$ are independent and uniform, and $S_b=F_b(X|_{I_b})$ with the zero-padded restriction. The secret is $S_{\bar C'}$. Bob holds the classical register $(S_{C'},\Theta,F_+,F_\times)$ and the quantum register $\bigotimes_iS_i(\sigma_{X_i,\Theta_i})$.
--   5. $\delta_{sec}=d(S_{\bar C'}|S_{C'}C'\rho_B)$ is the non-uniformity of this cq-state. $d(S_{\bar C'}|\Theta=\theta,S_{C'}C'\rho_B)$ is the same with $\Theta=\theta$ fixed, and $X,F_+,F_\times$ independent and uniform.
--   6. **Honest Bob (Step 2).** Measuring every qubit of $\bigotimes_i\sigma_{x_i,\theta_i}$ in basis $c$ gives the outcome $x'$ with probability $\prod_i\mathrm{Tr}(\sigma_{x'_i,c}\sigma_{x_i,\theta_i})$.
--
--   **Formalization Note.** Channels are the published Kraus-form `WildeQIT.QChannel`. $I_+,I_\times$ and $\Theta$ determine each other, so Bob's register holds $\Theta$. $C'$ is a fixed function of $S$, a constant, so its register is omitted: conditioning on a constant changes nothing (Eq. (2)). $\Delta_{\max}$ is the supremum over $\mathrm{Fin}\,n$, which is the maximum for $n\ge1$; every statement using it assumes $n\ge1$.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Protocol 1, pp. 3-4, and Sec. II.A (iii), p. 4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_6d.hex_d1.Def_NoisyStorageOT_TwoUniversal
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84

/-!
# Protocol 1, individual-storage attacks, `C′`, `Δ_max` and `δ_sec`

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3, pp. 3-4.

Protocol 1 `1-2 ROT^ℓ(C, T)`: "1. Alice picks `X ∈_R {0,1}^n` and `Θ ∈_R {+,×}^n`. Let
`I_b = {i | Θ_i = b}` for `b ∈ {+,×}`. At time `t = 0`, she sends `σ_{X_1,Θ_1} ⊗ … ⊗ σ_{X_n,Θ_n}` to
Bob. 2. Bob measures all qubits in the basis corresponding to his choice bit `C ∈ {+,×}`. This
yields outcome `X′ ∈ {0,1}^n`. 3. Alice picks two hash functions `F_+, F_× ∈_R 𝓕`, where `𝓕` is a
class of two-universal hash functions. At time `t = T`, she sends `I_+, I_×, F_+, F_×` to Bob.
Alice outputs `S_+ = F_+(X|_{I_+})` and `S_× = F_×(X|_{I_×})` [40]. 4. Bob outputs
`S_C = F_C(X′|_{I_C})`."

Sec. II.A (iii), p. 4: "Bob's collective storage cheating strategy can be described by some
super-operator `S = ⊗_{i=1}^n S_i` … We set `C′ ≡ +` if
`∏_i P_g(X_i|S_i(σ_+)) ≥ ∏_i P_g(X_i|S_i(σ_×))` and `C′ ≡ ×` otherwise. … `Δ_max := max_i Δ(S_i)`.
… the non-uniformity `δ_sec := d(S_{C̄′}|S_{C′} C′ ρ_B)` … Here `ρ_B` is the complete quantum
state of Bob's lab at the end of the protocol including the classical information
`I_+, I_×, F_+, F_×` he got from Alice and his quantum information `⊗_i S_i(σ_{X_i,Θ_i})`."

Encoding. An individual-storage attack is a family of Kraus-form channels
`S i : ℂ² → ℂ^{d i}` (Bob's initial partial measurement together with the storage noise; the
output dimension is arbitrary and finite). `I_+, I_×` are determined by `Θ` and conversely, so
Bob's classical register holds `Θ`. `C′` is a fixed function of `S` (a constant), so the register
holding it is omitted (conditioning on a constant changes nothing, Eq. (2)).
-/

open Matrix
open scoped Kronecker ComplexOrder

-- Bob's register is a product of five types; its `DecidableEq` instance needs a larger search.
set_option synthInstance.maxSize 1024

namespace NoisyStorageOT


/-- `I_b = {i | θ_i = b}`. -/
def indexSet {n : ℕ} (θ : Fin n → Basis) (b : Basis) : Finset (Fin n) :=
  Finset.univ.filter fun i => θ i = b

/-- The hash function `F_b` among `(F_+, F_×)`. -/
def hashFor {α : Type} (fplus fcross : α) : Basis → α
  | .plus => fplus
  | .cross => fcross

/-- **The choice bit `C′` (p. 4)**, a fixed function of the attack `S = ⊗_i S_i`:
`C′ = +` if `∏_i P_g(X_i|S_i(σ_+)) ≥ ∏_i P_g(X_i|S_i(σ_×))`, and `C′ = ×` otherwise. -/
noncomputable def choiceC' {n : ℕ} {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) : Basis :=
  if ∏ i, PgBasis (S i).apply .cross ≤ ∏ i, PgBasis (S i).apply .plus then .plus else .cross

/-- `Δ_max = max_i Δ(S_i)` (for `n ≥ 1`; the maximum over a finite nonempty index set). -/
noncomputable def DeltaMax {n : ℕ} {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) : ℝ :=
  ⨆ i, Delta (S i)

/-- Bob's quantum register after the attack: `⊗_i S_i(σ_{x_i,θ_i})`. -/
noncomputable def bobState {n : ℕ} {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) (x : Fin n → Bool)
    (θ : Fin n → Basis) : Matrix ((i : Fin n) → Fin (d i)) ((i : Fin n) → Fin (d i)) ℂ :=
  piTensor fun i => (S i).apply (bb84 (x i) (θ i))

/-- **The security cq-state of Protocol 1 (p. 4).** `X, Θ, F_+, F_×` independent and uniform
(on `{0,1}^n`, `{+,×}^n`, `𝓕`, `𝓕`); `S_b = F_b(pad(X|_{I_b}))`. The secret is `S_{C̄′}`; Bob holds
the classical register `(S_{C′}, Θ, F_+, F_×)` and the quantum register `⊗_i S_i(σ_{X_i,Θ_i})`. -/
noncomputable def secState {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
    (Fin ℓ → Bool) →
      Matrix (((Fin ℓ → Bool) × (Fin n → Basis) × ↥𝓕 × ↥𝓕) × ((i : Fin n) → Fin (d i)))
        (((Fin ℓ → Bool) × (Fin n → Basis) × ↥𝓕 × ↥𝓕) × ((i : Fin n) → Fin (d i))) ℂ :=
  cqOfEnsemble (Ω := (Fin n → Bool) × (Fin n → Basis) × ↥𝓕 × ↥𝓕)
    (fun _ => 1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n * (𝓕.card : ℝ) ^ 2))
    (fun ω => (hashFor ω.2.2.1 ω.2.2.2 (choiceC' S).other : Hash n ℓ)
      (restrictPad ω.1 (indexSet ω.2.1 (choiceC' S).other)))
    (fun ω => ((hashFor ω.2.2.1 ω.2.2.2 (choiceC' S) : Hash n ℓ)
      (restrictPad ω.1 (indexSet ω.2.1 (choiceC' S))), ω.2.1, ω.2.2.1, ω.2.2.2))
    (fun ω => bobState S ω.1 ω.2.1)

/-- **`δ_sec = d(S_{C̄′} | S_{C′} C′ ρ_B)` (p. 4).** -/
noncomputable def deltaSec {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) : ℝ :=
  nonUniformity (secState 𝓕 S)

/-- The security cq-state conditioned on `Θ = θ`: `X, F_+, F_×` independent and uniform; the
secret is `S_{C̄′}`, Bob holds `(S_{C′}, F_+, F_×)` and `⊗_i S_i(σ_{X_i,θ_i})`. -/
noncomputable def secStateGiven {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) (θ : Fin n → Basis) :
    (Fin ℓ → Bool) →
      Matrix (((Fin ℓ → Bool) × ↥𝓕 × ↥𝓕) × ((i : Fin n) → Fin (d i)))
        (((Fin ℓ → Bool) × ↥𝓕 × ↥𝓕) × ((i : Fin n) → Fin (d i))) ℂ :=
  cqOfEnsemble (Ω := (Fin n → Bool) × ↥𝓕 × ↥𝓕)
    (fun _ => 1 / ((2 : ℝ) ^ n * (𝓕.card : ℝ) ^ 2))
    (fun ω => (hashFor ω.2.1 ω.2.2 (choiceC' S).other : Hash n ℓ)
      (restrictPad ω.1 (indexSet θ (choiceC' S).other)))
    (fun ω => ((hashFor ω.2.1 ω.2.2 (choiceC' S) : Hash n ℓ)
      (restrictPad ω.1 (indexSet θ (choiceC' S))), ω.2.1, ω.2.2))
    (fun ω => bobState S ω.1 θ)

/-- `d(S_{C̄′} | Θ = θ, S_{C′} C′ ρ_B)` (p. 4). -/
noncomputable def deltaSecGiven {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) (θ : Fin n → Basis) : ℝ :=
  nonUniformity (secStateGiven 𝓕 S θ)

/-- Honest Bob's outcome distribution (Step 2): measuring every qubit of
`σ_{x_1,θ_1} ⊗ ⋯ ⊗ σ_{x_n,θ_n}` in the basis `c` yields `x′` with probability
`∏_i Tr(σ_{x′_i,c} σ_{x_i,θ_i})` (Born rule for the projective measurement `{σ_{0,c}, σ_{1,c}}`). -/
noncomputable def bobOutcomeProb {n : ℕ} (x : Fin n → Bool) (θ : Fin n → Basis) (c : Basis)
    (x' : Fin n → Bool) : ℝ :=
  ∏ i, ((bb84 (x' i) c * bb84 (x i) (θ i)).trace).re

end NoisyStorageOT


