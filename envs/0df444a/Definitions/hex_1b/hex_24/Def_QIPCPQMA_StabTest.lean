-- Prove2me | Definitions.hex_1b.hex_24.Def_QIPCPQMA_StabTest
-- name    : QIPCPQMA_StabTest
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:23.531836+00:00
-- url     : https://prove2.me/theorems/1b24da0a-a5e5-5b7d-be92-148d2a33037d
-- title:
--   The repeated random stabilizer test of a CSS code
-- statement:
--   **Definition 6.1.** Let $C=\mathrm{CSS}(H_X,H_Z)$ with $H_X\in\mathbb F_2^{c_X\times M}$, $H_Z\in\mathbb F_2^{c_Z\times M}$ and let $|\varphi\rangle$ be a state. The verifier performs $c$ times: sample $W\in\{X,Z\}$ uniformly, sample a uniform row $r_W$ of $H_W$, measure $W(r_W)$ and reject on outcome $-1$. It accepts if no test rejects.
--
--   For a sequence of checks $s=(s_1,\dots,s_c)$, each $X$-check having probability $1/(2c_X)$ and each $Z$-check $1/(2c_Z)$, all outcomes are $+1$ with probability $\|\Pi_{s_c}\cdots\Pi_{s_1}\varphi\|^2$, $\Pi_s=(I+W(r))/2$; the acceptance probability is the average of this over $s$.
--
--   This test is the quantum analogue of the classical local tester and appears in Lemma 6.2.
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 24, PDF 27, Definition 6.1

import Definitions.hex_ac.hex_95.Def_QIPCPQMA_CSS

/-!
# The repeated random stabilizer test of a CSS code

Baocheng Sun, Thomas Vidick, *Probabilistically Checking Quantum Proofs, with Interaction*,
arXiv:2606.09588v1, Definition 6.1 (p. 24, PDF 27).
-/

namespace QIPCPQMA

open Matrix

/-- One round of Definition 6.1 picks `W ∈ {X, Z}` uniformly and then a uniform row of `H_W`:
`inl k` is the `X`-check `X((H_X)_k)` (probability `1/(2c_X)`), `inr k` is the `Z`-check
`Z((H_Z)_k)` (probability `1/(2c_Z)`). -/
noncomputable def checkWeight {cX cZ : ℕ} : Fin cX ⊕ Fin cZ → ℝ
  | .inl _ => 1 / (2 * cX)
  | .inr _ => 1 / (2 * cZ)

/-- The projector `(I + W(r_W))/2` onto outcome `+1` of the sampled check. -/
noncomputable def checkProj {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) : Fin cX ⊕ Fin cZ → Matrix (F2Vec M) (F2Vec M) ℂ
  | .inl k => halfPlus (pauliX (HX k))
  | .inr k => halfPlus (pauliZ (HZ k))

/-- Definition 6.1: the probability that the verifier accepts `ψ` when it performs `c` rounds,
each measuring a random check `W(r_W)` and rejecting on outcome `-1`. For a check sequence
`s = (s_1, …, s_c)` (probability `∏_j checkWeight s_j`) the probability that all outcomes are
`+1` is `‖Π_{s_c} ⋯ Π_{s_1} ψ‖²`. -/
noncomputable def stabTestAccept {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (c : ℕ) (ψ : QVec M) : ℝ :=
  ∑ s : Fin c → Fin cX ⊕ Fin cZ, (∏ j, checkWeight (s j)) *
    nsq (((List.ofFn fun j => checkProj HX HZ (s j)).reverse.prod) *ᵥ ψ)

end QIPCPQMA


