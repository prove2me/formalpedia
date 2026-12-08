-- Prove2me | Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling
-- name    : MayersUSQC_Sampling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:19.453485+00:00
-- url     : https://prove2.me/theorems/7637dad1-b9e9-5ad3-8cdb-9ccd87a42bf5
-- title:
--   The fictive test: random tested and kept positions and the bound $\mu(\beta,n_D)$ (Lemma 2)
-- statement:
--   Every position $i$ of a finite set $D$ is independently put in $T$ with probability $p_T$, in $E$ with probability $p_E$, or discarded with probability $1-p_T-p_E$. A labelling $\ell:D\to\{T,E,\text{discarded}\}$ has probability $\prod_i\Pr(\ell(i))$. For an error string $e$ on $D$, $n_X$ is the number of positions labelled $X$ and $d_X$ the number of errors ($e[i]=1$) among them. The bound of Lemma 2 is
--   $$\mu(\beta,n_D)=\exp\Big(\frac{-\beta^2\min\{p_T^2,p_E^2\}}{2\delta+\beta}\,n_D+\frac{2\beta^2p_E^2}{(2\delta+\beta)^2}\Big),$$
--   which Theorem 1 uses with $\beta=\varepsilon$, $n_D=n_\Omega^{\min}$, $p_E=1-p_T$.
--
--   **Formalization Note** Errors are positions with $e[i]\ne0$ in `ZMod 2`. `fictiveMu δ pT pE β nD` is $\mu(\beta,n_D)$ with real division (the case $2\delta+\beta=0$ does not arise for $\delta\ge0$, $\beta>0$).
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Section 3.1 and Lemma 2, pp. 357–358; Theorem 1, p. 372

import Mathlib

/-!
# The fictive test: random tested and kept positions (Lemma 2)

Mayers, *Unconditional Security in Quantum Cryptography*, arXiv:quant-ph/9802025 (J. ACM 48(3)
text), Section 3.1 and Lemma 2, pp. 357–358, and the constants of Theorem 1, p. 372.

Every position `i ∈ D` is put in `T` with probability `p_T`, in `E` with probability `p_E`, or
discarded with probability `1 − p_T − p_E`, independently. A labelling `ℓ : D → Label` records
the outcome; its probability is the product of the per-position probabilities.
-/

namespace MayersUSQC

/-- Where a position goes in the fictive test: into `T`, into `E`, or discarded. -/
inductive Label
  | inT
  | inE
  | discarded
  deriving DecidableEq

instance : Fintype Label :=
  ⟨{.inT, .inE, .discarded}, by intro x; cases x <;> simp⟩

/-- The probability of one position's label: `p_T`, `p_E` or `1 − p_T − p_E`. -/
def labelProb (pT pE : ℝ) : Label → ℝ
  | .inT => pT
  | .inE => pE
  | .discarded => 1 - pT - pE

/-- The probability of a labelling of all positions (independent positions). -/
noncomputable def labellingProb {D : Type*} [Fintype D] (pT pE : ℝ) (ℓ : D → Label) : ℝ :=
  ∏ i, labelProb pT pE (ℓ i)

/-- `n_X`: the number of positions with label `L` (`X = T` or `E`). -/
def labelCount {D : Type*} [Fintype D] (ℓ : D → Label) (L : Label) : ℕ :=
  (Finset.univ.filter fun i => ℓ i = L).card

/-- `d_X`: the number of errors (positions `i` with `e[i] = 1`) with label `L`, that is the
weight of `e[X]`. -/
def labelErrors {D : Type*} [Fintype D] (e : D → ZMod 2) (ℓ : D → Label) (L : Label) : ℕ :=
  (Finset.univ.filter fun i => ℓ i = L ∧ e i ≠ 0).card

/-- Lemma 2 (p. 358): `μ(β, n_D) = exp(−β² min{p_T², p_E²} n_D / (2δ + β) + 2β² p_E² / (2δ + β)²)`.
Theorem 1 (p. 372) uses it with `β = ε`, `n_D = n_Ω^min`, `p_E = 1 − p_T`. -/
noncomputable def fictiveMu (δ pT pE β : ℝ) (nD : ℕ) : ℝ :=
  Real.exp (-β ^ 2 * min (pT ^ 2) (pE ^ 2) / (2 * δ + β) * nD + 2 * β ^ 2 * pE ^ 2 / (2 * δ + β) ^ 2)

end MayersUSQC


