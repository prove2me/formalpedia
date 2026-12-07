-- Prove2me | Definitions.hex_2b.hex_56.Def_QIPCPQMA_LTC
-- name    : QIPCPQMA_LTC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:37.894789+00:00
-- url     : https://prove2.me/theorems/2b569286-2c2b-5b0e-a576-0fdcafc2c25b
-- title:
--   Binary codes, Hamming distance, local testability and the row-sampling tester
-- statement:
--   Vectors over $\mathbb F_2$ are elements of $\mathbb F_2^n$; the **Hamming weight** $|x|$ counts nonzero coordinates and $d_H(x,y)=|x-y|$. A parity-check matrix $H\in\mathbb F_2^{m\times n}$ defines the code $C=\ker H$, and $d_H(x,C)=\min_{y\in C}|x-y|$.
--
--   **Definition 2.1.** $C=\ker H$ is *locally testable with soundness* $\rho$ if for every $x\in\mathbb F_2^n$
--
--   $$\frac1m|Hx|\ \ge\ \rho\,\frac{d_H(x,C)}{n}.$$
--
--   **Definition 2.2.** The local tester with $N$ repetitions samples rows $i_1,\dots,i_N\in[m]$ independently and uniformly and rejects iff some sampled check is violated, $H_{i_j}x=1$. Its rejection probability is the fraction of the $m^N$ row sequences on which a sampled check is violated; on a row sequence it reads the union of the supports of the sampled rows. The module also records the sample count $N=\lceil(\kappa/\rho)\log(1/\varepsilon)/(1-\varepsilon)\rceil$ (natural logarithm) of the amplified tester of Lemma 2.3, and the squared norm $\sum_i|\psi_i|^2$ and inner product of complex vectors used throughout the mission.
--
--   These objects are the classical half of the quantum locally testable codes used to encode witnesses.
--
--   **Formalization Note** $\mathbb F_2^n$ is `Fin n → ZMod 2`. Quantities like $\rho\,d_H/n$ are computed in $\mathbb R$; with $m=0$ or $n=0$ Lean's division by zero gives $0$.
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 10, PDF 13, Definitions 2.1 and 2.2; p. 10, PDF 13, Lemma 2.3 (sample count)

import Mathlib

/-!
# Binary linear codes, local testability and the row-sampling tester

Baocheng Sun, Thomas Vidick, *Probabilistically Checking Quantum Proofs, with Interaction*,
arXiv:2606.09588v1, Definitions 2.1 and 2.2 (p. 10, PDF 13).

Vectors over `𝔽₂` are functions `Fin n → ZMod 2`; a parity-check matrix is a matrix
`Matrix (Fin m) (Fin n) (ZMod 2)` and its code is the kernel `{x | H x = 0}`.
-/

namespace QIPCPQMA

open Matrix

/-- The space `𝔽₂ⁿ`. -/
abbrev F2Vec (n : ℕ) := Fin n → ZMod 2

/-- Hamming weight `|x|`: the number of nonzero coordinates. -/
def hw {n : ℕ} (x : F2Vec n) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

/-- Hamming distance `d_H(x, y) = |x - y|`. -/
def hamming {n : ℕ} (x y : F2Vec n) : ℕ := hw (x - y)

/-- The code `ker H = {x ∈ 𝔽₂ⁿ | Hx = 0}` of a parity-check matrix `H`. -/
def kerCode {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) : Set (F2Vec n) :=
  {x | H *ᵥ x = 0}

/-- Hamming distance from `x` to the code `ker H` (a nonempty set, it contains `0`):
`d_H(x, C) = min_{y ∈ C} |x - y|`. -/
noncomputable def distCode {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (x : F2Vec n) : ℕ :=
  sInf ((fun y => hamming x y) '' kerCode H)

/-- Definition 2.1: `C = ker H` (with `H ∈ 𝔽₂^{m×n}`) is locally testable with soundness `ρ`
if `(1/m)|Hx| ≥ ρ · d_H(x, C)/n` for every `x ∈ 𝔽₂ⁿ`. -/
def IsLTC {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ρ : ℝ) : Prop :=
  ∀ x : F2Vec n, ρ * (distCode H x : ℝ) / n ≤ (hw (H *ᵥ x) : ℝ) / m

/-- The rejection event of Definition 2.2 (with `c = N`) for the sampled rows
`s = (i₁, …, i_N)`: some sampled parity check `H_{i_j} x` equals `1`. -/
def rowTesterRejects {m n N : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (x : F2Vec n)
    (s : Fin N → Fin m) : Prop :=
  ∃ j, (H *ᵥ x) (s j) ≠ 0

/-- Definition 2.2 (local tester, `c = N` repetitions): the probability that the tester which
samples `N` rows of `H` independently and uniformly rejects `x`, i.e. the fraction of the
`m^N` row sequences on which some sampled check is violated. -/
noncomputable def rowTesterRejProb {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (N : ℕ)
    (x : F2Vec n) : ℝ :=
  ((Finset.univ.filter fun s : Fin N → Fin m => ∃ j, (H *ᵥ x) (s j) ≠ 0).card : ℝ) / (m : ℝ) ^ N

/-- The positions of `x` read by the tester on the row sequence `s`: the union of the supports
of the sampled rows. Its cardinality is the number of queries on that randomness. -/
def rowTesterQueries {m n N : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (s : Fin N → Fin m) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j, H (s j) i ≠ 0

/-- Squared norm `‖ψ‖² = ∑_y |ψ(y)|²` (for any finite index type). -/
noncomputable def nsq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ := ∑ i, ‖ψ i‖ ^ 2

/-- Inner product `⟨φ|ψ⟩ = ∑_y conj(φ(y)) ψ(y)`. -/
noncomputable def qinner {ι : Type*} [Fintype ι] (φ ψ : ι → ℂ) : ℂ :=
  ∑ i, star (φ i) * ψ i

/-- The number of row samples used by the tester of Lemma 2.3 (second part):
`N = ⌈(κ/ρ) · log(1/ε)/(1 - ε)⌉` (natural logarithm). -/
noncomputable def amplifiedSamples (κ ρ ε : ℝ) : ℕ :=
  ⌈κ / ρ * Real.log (1 / ε) / (1 - ε)⌉₊

end QIPCPQMA


