-- Prove2me | Definitions.hex_7f.hex_4f.Def_UntelegraphableEnc_Collusion
-- name    : UntelegraphableEnc_Collusion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:02:28.354842+00:00
-- url     : https://prove2.me/theorems/7f4f49ad-a959-5d43-98b0-a8884d0f142c
-- title:
--   Definition 6 — telegraphing-distinguishing attacks with collusion and their value t(Q|A)
-- statement:
--   **Definition 6.** A telegraphing-distinguishing attack with collusion against $\mathcal Q$ consists of $Q$ rounds, a finite set $X$, probability distributions $p(\cdot|x,k)$ on $\{0,1\}$, Hilbert spaces $H_i$ for $i\in[Q+1]$ with $H_0=\mathbb C$, generalised measurements $\{V^i_{m_0,m_1}\}_{(m_0,m_1)\in M^2,m_0\ne m_1}$ ($i\in[Q]$) and a POVM $\{P_x\}_{x\in X}$ on $H_Q\otimes H$. Its value is
--   $$t(\mathcal Q|\mathcal A)=\int_K\frac12\sum_{b,x,m^{(1)},\dots,m^{(Q)}}p(b|x,k)\operatorname{Tr}\Big[P_x\cdot V^{Q-1}_{m^{(Q)}}\cdots\big(V^0_{m^{(1)}}(V^0_{m^{(1)}})^\dagger\otimes\sigma^k_{m^{(1)}_b}\big)\cdots(V^{Q-1}_{m^{(Q)}})^\dagger\otimes\sigma^k_{m^{(Q)}_b}\Big]\,d\pi(k).$$
--   Round structure (as in the proof of Theorem 7, p. 20): $V^0:H_0=\mathbb C\to H_1$ chooses the first pair $(m^{(1)}_0,m^{(1)}_1)$ and the ciphertext $\sigma^k_{m^{(1)}_b}$ is appended; for $1\le i\le Q-1$, $V^i:H_i\otimes H\to H_{i+1}$ chooses the next pair and $\sigma^k_{m^{(i+1)}_b}$ is appended; finally $\{P_x\}$ is measured on $H_Q\otimes H$ and $b$ is guessed with probability $p(b|x,k)$.
--
--   **Formalization Note** $Q=q+1\ge1$ (for $Q=0$ the printed value contains no pair and no ciphertext). The printed domain "$H_i\otimes H$" of $V^0$ is read as $H_0=\mathbb C$ (otherwise a ciphertext would be consumed before a pair is chosen), as the proof of Theorem 7 does. $H_0=\mathbb C^1$, $H_i=\mathbb C^{\dim_i}$, $X=\{0,\dots,|X|-1\}$, bits are booleans. The generalised-measurement condition $\sum V^*V=I$ is imposed on the $Q$ measurements used; $p(b|x,k)$ is required measurable in $k$.
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Definition 6, pp. 10–11

import Mathlib
import Definitions.hex_da.hex_8c.Def_UntelegraphableEnc_QECM

/-!
# Telegraphing-distinguishing attacks with collusion (Definition 6)

Broadbent, Culf, Rochette, arXiv:2510.00903v1, Definition 6, pp. 10–11, with the round structure
used in the proof of Theorem 7 (p. 20).

An attack with collusion against `Q = (M, K, π, H, {σ^k_m})` has `Q ≥ 1` rounds, a finite set `X`
of telegraphing messages, guessing distributions `p(·|x, k)` on `{0, 1}`, memory spaces `H_i`
(`i ∈ [Q+1]`, `H_0 = ℂ`), generalised measurements `{V^i_{m_0,m_1}}_{m_0 ≠ m_1}` (`i ∈ [Q]`) whose
outcomes are the ordered pairs of distinct messages, and a final POVM `{P_x}_{x ∈ X}` on `H_Q ⊗ H`.
Round 1 applies `V^0 : H_0 → H_1` (outcome: the first pair `(m^{(1)}_0, m^{(1)}_1)`) and appends the
ciphertext `σ^k_{m^{(1)}_b}`; round `i+1` (`1 ≤ i ≤ Q-1`) applies `V^i : H_i ⊗ H → H_{i+1}` (outcome:
the next pair) and appends `σ^k_{m^{(i+1)}_b}`; finally `{P_x}` is measured on `H_Q ⊗ H` and the bit
`b` is guessed with probability `p(b|x, k)`:

`t(Q|A) = ∫_K ½ Σ_{b, x, m^{(1)}, …, m^{(Q)}} p(b|x,k) Tr[P_x · V^{Q-1}_{m^{(Q)}} ⋯ (V^0_{m^{(1)}} (V^0_{m^{(1)}})† ⊗ σ^k_{m^{(1)}_b}) ⋯ (V^{Q-1}_{m^{(Q)}})† ⊗ σ^k_{m^{(Q)}_b}] dπ(k)`.

**Formalization Note.** The number of rounds is `Q = q + 1` (`q : ℕ`), so `Q ≥ 1` (with `Q = 0` the
printed value has no ciphertext and no pair). `H_0 = ℂ = ℂ^{Fin 1}`, `H_i = ℂ^{dim i}` for
`i ≥ 1`, `X = Fin xCard`; `V0` is `V^0 : H_0 → H_1` and `V i` is `V^{i+1} : H_{i+1} ⊗ H → H_{i+2}`.
Bits are `Bool` (`false` = 0, `true` = 1); the message of a pair `(m_0, m_1)` selected by `b` is
`m_b`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace UntelegraphableEnc

/-- The ordered pairs `(m_0, m_1) ∈ M²` with `m_0 ≠ m_1` (the outcome set of the generalised
measurements of Definition 6, written `M^{(2)}` on p. 20). -/
abbrev DistinctPair (M : Type) : Type := {p : M × M // p.1 ≠ p.2}

/-- The message `m_b` of a pair `(m_0, m_1)` selected by the bit `b` (`false` = 0, `true` = 1). -/
def selMsg {M : Type} (pr : DistinctPair M) (b : Bool) : M := if b then pr.1.2 else pr.1.1

/-- The data of a telegraphing-distinguishing attack with collusion against `Q` (Definition 6,
pp. 10–11), with `q + 1` rounds. The conditions are `IsCollusionAttack`. -/
structure CollusionAttack (Q : QECM) where
  /-- the number of rounds is `q + 1` -/
  q : ℕ
  /-- the finite set of telegraphing messages is `X = Fin xCard` -/
  xCard : ℕ
  /-- the guessing distribution `p(b|x, k)` -/
  p : Fin xCard → Q.K → Bool → ℝ
  /-- `dim H_i` for `i ≥ 1` (`H_0 = ℂ`) -/
  dim : ℕ → ℕ
  /-- `V^0_{m_0,m_1} : H_0 = ℂ → H_1` -/
  V0 : DistinctPair Q.M → Matrix (Fin (dim 1)) (Fin 1) ℂ
  /-- `V^{i+1}_{m_0,m_1} : H_{i+1} ⊗ H → H_{i+2}` -/
  V : (i : ℕ) → DistinctPair Q.M → Matrix (Fin (dim (i + 2))) (Fin (dim (i + 1)) × Q.ι) ℂ
  /-- the final POVM `{P_x}_{x ∈ X}` on `H_Q ⊗ H` -/
  P : Fin xCard → Matrix (Fin (dim (q + 1)) × Q.ι) (Fin (dim (q + 1)) × Q.ι) ℂ

/-- The conditions of Definition 6: each `p(·|x, k)` is a probability distribution on `{0, 1}`,
measurable in `k`; `{V^0_{m_0,m_1}}` and `{V^i_{m_0,m_1}}` (`1 ≤ i ≤ Q - 1`) are generalised
measurements (`Σ V*V = I`); `{P_x}` is a POVM. -/
def IsCollusionAttack {Q : QECM} (A : CollusionAttack Q) : Prop :=
  (∀ x k b, 0 ≤ A.p x k b) ∧ (∀ x k, A.p x k false + A.p x k true = 1) ∧
    (∀ x b, Measurable fun k => A.p x k b) ∧
    ∑ pr, (A.V0 pr)ᴴ * A.V0 pr = 1 ∧
    (∀ i, i + 2 ≤ A.q + 1 → ∑ pr, (A.V i pr)ᴴ * A.V i pr = 1) ∧
    IsPOVM A.P

/-- The unnormalised state on `H_{j+1} ⊗ H` after `j + 1` rounds, for the pairs
`m^{(1)}, …, m^{(j+1)}` (`ms : Fin (j+1) → DistinctPair M`), the bit `b` and the key `k`:
`(V^0 V^{0†}) ⊗ σ^k_{m^{(1)}_b}` after round 1 and
`(V^j ρ_j V^{j†}) ⊗ σ^k_{m^{(j+1)}_b}` after round `j + 1`. -/
def collState {Q : QECM} (A : CollusionAttack Q) (k : Q.K) (b : Bool) :
    (j : ℕ) → (Fin (j + 1) → DistinctPair Q.M) →
      Matrix (Fin (A.dim (j + 1)) × Q.ι) (Fin (A.dim (j + 1)) × Q.ι) ℂ
  | 0, ms => (A.V0 (ms 0) * (A.V0 (ms 0))ᴴ) ⊗ₖ Q.σ k (selMsg (ms 0) b)
  | j + 1, ms =>
      (A.V j (ms (Fin.last (j + 1))) * collState A k b j (Fin.init ms) *
          (A.V j (ms (Fin.last (j + 1))))ᴴ) ⊗ₖ Q.σ k (selMsg (ms (Fin.last (j + 1))) b)

/-- The **value** `t(Q|A)` of an attack with collusion (Definition 6, p. 11):
`∫_K ½ Σ_{b ∈ {0,1}} Σ_{x ∈ X} Σ_{m^{(1)}, …, m^{(Q)}} p(b|x,k) Tr[P_x ρ^{k,b}_{m^{(1)},…,m^{(Q)}}] dπ(k)`. -/
noncomputable def collusionValue {Q : QECM} (A : CollusionAttack Q) : ℝ :=
  ∫ k, (1 / 2 : ℝ) * ∑ b : Bool, ∑ x, ∑ ms : Fin (A.q + 1) → DistinctPair Q.M,
      A.p x k b * ((A.P x * collState A k b A.q ms).trace).re ∂Q.π

end UntelegraphableEnc


