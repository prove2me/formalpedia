-- Prove2me | Definitions.hex_0b.hex_93.Def_UnivCorrDetect_SRCode
-- name    : UnivCorrDetect_SRCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:18.070583+00:00
-- url     : https://prove2.me/theorems/0b93811c-df61-5db7-ae3e-371fae520323
-- title:
--   Definition 9 — shared-randomness-assisted cq code with i.i.d. shared symbols, and its error (57)
-- statement:
--   A cq channel is $W:\mathcal X\to\mathcal D(\mathcal H_B)$, $x\mapsto\rho^x$. A shared-randomness-assisted code for $n$ uses with $M$ messages consists of the number $k$ of shared symbols, an encoder $f:[M]\times\mathcal X^k\to\mathcal X^n$, and for each value $s$ of the shared randomness a POVM $\{\Lambda^s_m\}_{m\in[M]}$ on $\mathcal H_B^{\otimes n}$. In Theorem 10 the shared randomness $S$ is $k$ i.i.d. samples of a distribution $p$ that the code does not know. The error of message $m$ (Eq. (57)) is
--   $$1-\mathbb E_{S\sim p^{\otimes k}}\operatorname{Tr}[\Lambda^S_m\rho^{f(m,S)}],\qquad \rho^{x^n}=\rho^{x_1}\otimes\cdots\otimes\rho^{x_n}.$$
--   **Formalization Note.** Definition 9 lists $p_X$ in the code triple; here nature supplies $p$ and the code is everything else, which is the setting of Theorem 10.
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Definition 9, p. 10

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic

/-!
# Shared-randomness-assisted classical–quantum channel codes (Definition 9)

arXiv:2609.29954v1, Definition 9 and Theorem 10 (p. 10).

A cq channel is `W : X → D(H_B)`, `x ↦ ρ^x`. In Theorem 10 the shared random variable `S` is a
string of `k` i.i.d. samples of a distribution `p` on `X` that the code does not know: the code fixes
`k`, the encoder `f : [M] × X^k → X^n` and Bob's POVMs `{Λ^s_m}_m` (one for each value `s` of `S`);
nature supplies `p`. The error of message `m` is Eq. (57),
`1 − E_{S ∼ p^{⊗k}} Tr[Λ^S_m ρ^{f(m,S)}]`, with `ρ^{x^n} = ρ^{x_1} ⊗ ⋯ ⊗ ρ^{x_n}`.
-/

namespace UnivCorrDetect

open Matrix

/-- A shared-randomness-assisted code for `n` uses of a cq channel with `M` messages
(Definition 9), the shared randomness being `k` i.i.d. symbols of `X`. -/
structure SRCode (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (n M : ℕ) where
  /-- Number of i.i.d. shared symbols. -/
  k : ℕ
  /-- Encoder `f : [M] × X^k → X^n`. -/
  f : Fin M → (Fin k → X) → (Fin n → X)
  /-- Bob's decoding POVM `{Λ^s_m}_m` for each value `s` of the shared randomness. -/
  Λ : (Fin k → X) → Fin M → Matrix (Fin n → B) (Fin n → B) ℂ
  /-- Each `{Λ^s_m}_m` is a POVM. -/
  povm : ∀ s, IsPOVM (Λ s)

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] {n M : ℕ}

/-- The error probability of message `m` (Eq. (57)) when the shared randomness is i.i.d. `p`
and the channel is `W`: `1 − Σ_s p^{⊗k}(s) Tr[Λ^s_m ρ^{f(m,s)}]`. -/
noncomputable def SRCode.error (code : SRCode X B n M) (p : X → ℝ)
    (W : X → Matrix B B ℂ) (m : Fin M) : ℝ :=
  1 - ∑ s : Fin code.k → X,
    iidProb p s * (code.Λ s m * tensorProd (fun i => W (code.f m s i))).trace.re

end UnivCorrDetect


