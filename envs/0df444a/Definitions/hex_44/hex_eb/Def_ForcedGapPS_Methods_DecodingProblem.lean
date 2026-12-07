-- Prove2me | Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
-- name    : ForcedGapPS_Methods_DecodingProblem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:06.540622+00:00
-- url     : https://prove2.me/theorems/44eb2473-e7a6-589d-ad15-67587ea1e1e6
-- title:
--   Decoding problems $(H,A,p)$, likelihoods, logical class probabilities, MLD and the Exact Gap
-- statement:
--   A **decoding problem** $(H,A,p)$ consists of a parity-check matrix $H\in\mathbb F_2^{M\times N}$ (rows are detectors), an action matrix $A\in\mathbb F_2^{K\times N}$ (rows are logical observables; row $i$ is the observable $A_i$) and a prior probability vector $p\in[0,1/2)^N$: there are $N$ possible faults, fault $j$ occurring independently with probability $p_j$. A **decoding instance** is a syndrome $\sigma\in\mathbb F_2^M$.
--
--   The module defines:
--
--   1. the **likelihood** of $e\in\mathbb F_2^N$,
--   $$\mathbb P[e]=\prod_{j=1}^N(1-p_j)^{1-e_j}\,p_j^{e_j};$$
--   2. the **logical class probability** of $\lambda\in\mathbb F_2^K$ for the syndrome $\sigma$,
--   $$\mathbb P_L[\lambda]=\sum_{e\in\mathbb F_2^N}\mathbb P[e]\,\mathbf 1[H\cdot e=\sigma]\,\mathbf 1[A\cdot e=\lambda],$$
--   the joint probability of class $\lambda$ and syndrome $\sigma$;
--   3. **most-likely classes** $\lambda^*$ (the maximizers of $\mathbb P_L$, ties allowed) and the **MLD value** $\max_\lambda\mathbb P_L[\lambda]$;
--   4. for a class $\lambda^*$, the values $\mathbb P_L[\lambda^{**}]=\max\{\mathbb P_L[\lambda]:\lambda\ne\lambda^*\}$ and $\mathbb P_L[\lambda^{*i}]=\max\{\mathbb P_L[\lambda]:\lambda_i\ne\lambda^*_i\}$;
--   5. the **Exact Gap**, Eq. (1),
--   $$\text{Exact Gap}=\log\mathbb P_L[\lambda^*]-\log\mathbb P_L[\lambda^{**}];$$
--   6. the **modified problem** $(H^{(i)},A,p)$, where $H^{(i)}\in\mathbb F_2^{(M+1)\times N}$ is $H$ with row $i$ of $A$ appended at the bottom, and the **modified syndrome** $\sigma^{(i)}=(\sigma,b)$, $\sigma$ with a bit $b$ appended.
--
--   These are the objects of the Motivating scenario, in which maximum-likelihood decoding is assumed available.
--
--   **Formalization Note** Logarithms take values in the extended reals with $\log 0=-\infty$, so the Exact Gap is $+\infty$ when $\mathbb P_L[\lambda^{**}]=0<\mathbb P_L[\lambda^*]$ and $-\infty$ when all class probabilities vanish (where the paper's expression is undefined). The maximum defining $\mathbb P_L[\lambda^{**}]$ is over a nonempty set only when $K\ge1$; for $K=0$ it is the junk value $0$, and every theorem using it assumes $K\ge1$. Indices are `Fin M`, `Fin N`, `Fin K`; $\mathbb F_2$ is `ZMod 2`.
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Methods, Decoding setup and Motivating scenario, PDF 2 (decoding problem, P[e], P_L, MLD, Eq. (1)); footnote 1, PDF 2; modified instance, PDF 3; Fig. 1, PDF 4

import Mathlib

/-!
Decoding problems, likelihoods, logical class probabilities, maximum-likelihood decoding and the
Exact Gap (Wills, Yoder, Chuang, *Forced Gap Post-Selection for Quantum LDPC Codes and their
Operations*, arXiv:2605.20346v2, Methods, "Decoding setup" and "Motivating scenario", PDF 2-3,
footnote 1; modified instance PDF 3 and Fig. 1, PDF 4).
-/

namespace ForcedGapPS.Methods

open Matrix

/-- A decoding problem `(H, A, p)` (PDF 2): a parity-check matrix `H ∈ 𝔽₂^{M×N}` (rows = detectors),
an action matrix `A ∈ 𝔽₂^{K×N}` (rows = logical observables) and a prior probability vector
`p ∈ [0, 1/2)^N` (one probability per fault). -/
structure DecodingProblem (M N K : ℕ) where
  /-- parity-check matrix `H ∈ 𝔽₂^{M×N}` -/
  H : Matrix (Fin M) (Fin N) (ZMod 2)
  /-- action matrix `A ∈ 𝔽₂^{K×N}` -/
  A : Matrix (Fin K) (Fin N) (ZMod 2)
  /-- prior fault probabilities `p ∈ [0, 1/2)^N` -/
  p : Fin N → ℝ
  p_nonneg : ∀ j, 0 ≤ p j
  p_lt_half : ∀ j, p j < 1 / 2

namespace DecodingProblem

variable {M N K : ℕ} (D : DecodingProblem M N K)

/-- Likelihood of a fault configuration / correction `e ∈ 𝔽₂^N` under independent faults
(footnote 1): `P[e] = ∏_{j=1}^N (1 - p_j)^{1 - e_j} p_j^{e_j}`, with `e_j ∈ {0,1}` read as a
natural number. -/
noncomputable def prob (e : Fin N → ZMod 2) : ℝ :=
  ∏ j, (1 - D.p j) ^ (1 - (e j).val) * D.p j ^ (e j).val

/-- Logical class probability (PDF 2):
`P_L[λ] = Σ_{e ∈ 𝔽₂^N} P[e] 1[H·e = σ] 1[A·e = λ]`, the joint probability of class `λ` and
syndrome `σ`. -/
noncomputable def classProb (σ : Fin M → ZMod 2) (lam : Fin K → ZMod 2) : ℝ :=
  ∑ e : Fin N → ZMod 2, if D.H *ᵥ e = σ ∧ D.A *ᵥ e = lam then D.prob e else 0

/-- `λ*` is a most-likely logical class for syndrome `σ`: a maximizer of `P_L` (ties allowed). -/
def IsMostLikelyClass (σ : Fin M → ZMod 2) (lam : Fin K → ZMod 2) : Prop :=
  ∀ mu : Fin K → ZMod 2, D.classProb σ mu ≤ D.classProb σ lam

/-- The value returned by maximum-likelihood decoding (MLD) on the instance `(H, A, p, σ)`:
`max_{λ ∈ 𝔽₂^K} P_L[λ] = P_L[λ*]` (a maximum over a finite nonempty set). -/
noncomputable def mldValue (σ : Fin M → ZMod 2) : ℝ :=
  ⨆ mu : Fin K → ZMod 2, D.classProb σ mu

/-- `P_L[λ**] = max {P_L[λ] : λ ≠ λ*}`, the probability of the second most-likely logical class
relative to the class `λ*` (PDF 2). The index set is nonempty exactly when `K ≥ 1`; for `K = 0`
the real supremum over the empty set is the junk value `0`. -/
noncomputable def secondValue (σ : Fin M → ZMod 2) (lstar : Fin K → ZMod 2) : ℝ :=
  ⨆ mu : {mu : Fin K → ZMod 2 // mu ≠ lstar}, D.classProb σ mu

/-- `P_L[λ*i] = max {P_L[λ] : λ_i ≠ λ*_i}`, the probability of the most-likely class among the
classes differing from `λ*` in the `i`-th bit (PDF 2). The index set is always nonempty. -/
noncomputable def compValue (σ : Fin M → ZMod 2) (lstar : Fin K → ZMod 2) (i : Fin K) : ℝ :=
  ⨆ mu : {mu : Fin K → ZMod 2 // mu i ≠ lstar i}, D.classProb σ mu

/-- Natural logarithm of a nonnegative real number as an extended real, with `log 0 = ⊥ = -∞`. -/
noncomputable def elog (x : ℝ) : EReal := ENNReal.log (ENNReal.ofReal x)

/-- The Exact Gap, Eq. (1) (PDF 2): `log P_L[λ*] - log P_L[λ**]`, in `EReal` with `log 0 = -∞`;
it is `+∞` when `P_L[λ**] = 0 < P_L[λ*]` and `-∞` when both vanish (where the paper's
expression is undefined). -/
noncomputable def exactGap (σ : Fin M → ZMod 2) (lstar : Fin K → ZMod 2) : EReal :=
  elog (D.classProb σ lstar) - elog (D.secondValue σ lstar)

/-- The modified decoding problem `(H^(i), A, p)` (PDF 3; Fig. 1, PDF 4): `H^(i) ∈ 𝔽₂^{(M+1)×N}`
is `H` with the `i`-th row of `A` appended as its last row; `A` and `p` are unchanged. -/
def modified (i : Fin K) : DecodingProblem (M + 1) N K where
  H := Matrix.of (Fin.snoc (α := fun _ => Fin N → ZMod 2) (fun r => D.H r) (D.A i))
  A := D.A
  p := D.p
  p_nonneg := D.p_nonneg
  p_lt_half := D.p_lt_half

end DecodingProblem

/-- The modified syndrome `σ^(i) = (σ, b) ∈ 𝔽₂^{M+1}`: `σ` with the bit `b` appended as its last
entry. In the motivating scenario `b = 1 - λ*_i` (PDF 3); in a forced run `b = 1 ⊕ L^(0)_i`
(Fig. 1, PDF 4). -/
def appendBit {M : ℕ} (σ : Fin M → ZMod 2) (b : ZMod 2) : Fin (M + 1) → ZMod 2 :=
  Fin.snoc (α := fun _ => ZMod 2) σ b

end ForcedGapPS.Methods


