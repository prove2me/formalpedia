-- Prove2me | Definitions.hex_21.hex_e6.Def_QIPCPQMA_PCPP
-- name    : QIPCPQMA_PCPP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:26.49548+00:00
-- url     : https://prove2.me/theorems/21e6ca7e-bbd0-5389-b459-23f4c152cc25
-- title:
--   PCPs of proximity and the PCPP test on a superposition
-- statement:
--   A **PCPP verifier** receives an explicit input $u$, oracle access to $y\in\mathbb F_2^{\ell_y}$ and to a proof $\pi\in\mathbb F_2^{\ell_w}$, and a uniformly random string of $\ell_r$ bits, and accepts or rejects. The relative distance on $\mathbb F_2^\ell$ is $\mathrm{dist}(y,z)=d_H(y,z)/\ell$.
--
--   **Definition 2.22.** $T$ is a PCPP for a pair language $L$ with proximity parameter $\delta\in[0,1]$ and soundness error $s\in[0,1]$ if
--
--   1. *completeness*: for $(u,y)\in L$ some proof $\pi$ makes $T(u)$ accept $y\circ\pi$ with probability $1$;
--   2. *soundness*: if $y$ is $\delta$-far from $L(u)=\{z:(u,z)\in L\}$, i.e. at relative distance more than $\delta$ from each of its elements, then every $\pi$ is accepted with probability strictly less than $s$.
--
--   **Definition 7.3.** On a state $\sum\alpha_{o,u,e,b}|o\rangle_{\mathsf O}|u\rangle_{\mathsf U}|e\rangle_{\mathsf E}|b\rangle_{\mathsf B}$ the verifier measures $\mathsf U,\mathsf E,\mathsf B$ in the computational basis and runs the PCPP verifier on input $(g_u,e)$ with proof $b$; it accepts with probability $\sum|\alpha_{o,u,e,b}|^2\Pr[T\text{ accepts }(u,e,b)]$.
--
--   **Formalization Note** The explicit input $g_u$ of Definition 7.3 is determined by the fixed circuit $g$ and the claimed value $u$, so the verifier receives $u$. The concrete PCPP of Lemma 2.24 is not formalized; Lemmas 7.4 and 9.5 assume an arbitrary PCPP with the stated parameters.
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 16, PDF 19, Definitions 2.21-2.22; p. 17, PDF 20, Definition 2.27; p. 29, PDF 32, Definition 7.3

import Definitions.hex_2b.hex_56.Def_QIPCPQMA_LTC

/-!
# PCPs of proximity and the PCPP test on a superposition

Baocheng Sun, Thomas Vidick, *Probabilistically Checking Quantum Proofs, with Interaction*,
arXiv:2606.09588v1, Definitions 2.21–2.22 (p. 16, PDF 19), 2.27 (p. 17, PDF 20) and 7.3
(p. 29, PDF 32).

The explicit input of the PCPP (the circuit `g_u` of Definition 7.3, built from a fixed `g` and
the claimed output `u`) is represented by `u` itself, an element of a type `Inst`; the oracle
input `y` has `ly` bits, the proof `π` has `lw` bits, the randomness has `lr` bits.
-/

namespace QIPCPQMA

/-- A PCPP verifier: on explicit input `u`, oracle `y`, proof `π` and random string `ρ` it
accepts (`true`) or rejects (Definition 2.27's `T(f_x, y, w; r)`). -/
structure PCPPVerifier (Inst : Type*) (ly lw lr : ℕ) where
  /-- The verifier's decision. -/
  decide : Inst → F2Vec ly → F2Vec lw → (Fin lr → Bool) → Bool

/-- The acceptance probability of `T` on `(u, y ∘ π)` over a uniform random string. -/
noncomputable def PCPPVerifier.accProb {Inst : Type*} {ly lw lr : ℕ}
    (T : PCPPVerifier Inst ly lw lr) (u : Inst) (y : F2Vec ly) (π : F2Vec lw) : ℝ :=
  ((Finset.univ.filter fun ρ : Fin lr → Bool => T.decide u y π ρ = true).card : ℝ) / 2 ^ lr

/-- Relative Hamming distance `dist(y, z) = d_H(y, z)/ℓ` on `𝔽₂^ℓ`. -/
noncomputable def relDist {l : ℕ} (y z : F2Vec l) : ℝ := (hamming y z : ℝ) / l

/-- Definition 2.22: `T` is a PCPP for the pair language `L` (`L u y` means `(u, y) ∈ L`) with
proximity parameter `δ ∈ [0,1]` and soundness error `s ∈ [0,1]`:
* completeness: if `(u, y) ∈ L` some proof `π` makes `T(u)` accept `y ∘ π` with probability `1`;
* soundness: if `y` is `δ`-far from `L(u) = {z : (u, z) ∈ L}` (relative distance `> δ` from
  every element), every `π` is accepted with probability strictly less than `s`. -/
def IsPCPP {Inst : Type*} {ly lw lr : ℕ} (T : PCPPVerifier Inst ly lw lr)
    (L : Inst → F2Vec ly → Prop) (δ s : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
  (∀ u y, L u y → ∃ π, T.accProb u y π = 1) ∧
  (∀ u y, (∀ z, L u z → δ < relDist y z) → ∀ π, T.accProb u y π < s)

/-- Definition 7.3: the verifier measures the registers `U`, `E`, `B` of the state
`∑ α_{o,u,e,b} |o⟩|u⟩|e⟩|b⟩` in the computational basis and runs the PCPP verifier on
`(g_u, e)` with proof `b`; its acceptance probability is `∑ |α_{o,u,e,b}|² Pr[T accepts]`. -/
noncomputable def pcppAccept {O Inst : Type*} [Fintype O] [Fintype Inst] {ly lw lr : ℕ}
    (T : PCPPVerifier Inst ly lw lr) (α : O × Inst × F2Vec ly × F2Vec lw → ℂ) : ℝ :=
  ∑ q, ‖α q‖ ^ 2 * T.accProb q.2.1 q.2.2.1 q.2.2.2

/-- The rejection probability `∑ |α_{o,u,e,b}|² (1 − Pr[T accepts])` of the same test. -/
noncomputable def pcppReject {O Inst : Type*} [Fintype O] [Fintype Inst] {ly lw lr : ℕ}
    (T : PCPPVerifier Inst ly lw lr) (α : O × Inst × F2Vec ly × F2Vec lw → ℂ) : ℝ :=
  ∑ q, ‖α q‖ ^ 2 * (1 - T.accProb q.2.1 q.2.2.1 q.2.2.2)

end QIPCPQMA


