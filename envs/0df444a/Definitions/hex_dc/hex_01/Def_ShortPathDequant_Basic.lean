-- Prove2me | Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
-- name    : ShortPathDequant_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:50.594675+00:00
-- url     : https://prove2.me/theorems/dc01751c-4ad8-59c1-b457-0c2121aeb8ab
-- title:
--   Binary entropy in bits, the cube $\{-1,1\}^n$, Hamming balls, $o(n)$ and uniform sample sources
-- statement:
--   This module fixes the basic objects of the paper.
--
--   1. The **binary entropy in bits** $h(t)=-t\log_2 t-(1-t)\log_2(1-t)$ for $0\le t\le 1$, with $h(0)=h(1)=0$.
--   2. The **Boolean cube** $\{-1,1\}^n$, encoded as Boolean vectors: the coordinate value `true` stands for $-1$ and `false` for $+1$, so that $\mathrm{sgn}(\texttt{true})=-1$. The coordinatewise product $(x\odot t)_i=x_it_i$ of sign vectors becomes coordinatewise exclusive or, and the weight $\mathrm{wt}(t)=\#\{i:t_i=-1\}$ counts the `true` coordinates.
--   3. The **Hamming ball** $B(x,r)=\{y: d_H(x,y)\le r\}$ and the **restricted Hamming ball**
--   $$B_L(x,r)=\{y\in\{-1,1\}^n:\{i:x_i\ne y_i\}\subseteq L,\ d_H(x,y)\le r\}.$$
--   4. For an objective $H$ on the cube, its minimum $H_{\min}=\min_x H(x)$ and the **threshold set** $T_\eta=\{x:H(x)\le(1-\eta)H_{\min}\}$.
--   5. A function $f:\mathbb N\to\mathbb R$ is $o(n)$ when $f(n)/n\to0$.
--   6. A **uniform sample source**: a family $(Z_i)_{i\in\iota}$ of mutually independent random variables on a probability space, each uniformly distributed on a finite set. Every randomized algorithm of the mission reads its randomness from such a source.
--
--   These are the objects in which every statement of the mission is written.
--
--   **Formalization Note** Mathlib's `Real.binEntropy` uses the natural logarithm; $h$ is it divided by $\ln 2$.
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Section 2 (p. 7–8), Section 3 (binary entropy, p. 12), Sections 3.1–3.2 (Hamming and restricted balls), p. 7–17 (PDF 9–19)

import Mathlib

/-!
# Binary entropy in bits, the Boolean cube, Hamming balls, `o(n)` and uniform sample sources

Le Gall and Tamaki, *Dequantizing Short-Path Quantum Algorithms*, arXiv:2604.12131v1,
Section 2 (pp. 7–8, PDF 9–10), Section 3 (p. 12, PDF 14: binary entropy `h`),
Section 3.1 (p. 14, PDF 16: Hamming distance, Hamming ball) and Section 3.2
(p. 17, PDF 19: restricted Hamming ball `B_L(x, r)`).

The cube `{−1, 1}^n` is encoded as `Fin n → Bool`, a coordinate `true` standing for `−1` and
`false` for `+1` (`sgn`). Coordinatewise multiplication `x ⊙ y` of sign vectors is `xor`
(`odot`), and the Hamming distance is Mathlib's `hammingDist`.
-/

noncomputable section

namespace ShortPathDequant

open MeasureTheory ProbabilityTheory Filter

/-- The binary entropy in bits, `h(t) = −t log₂ t − (1 − t) log₂ (1 − t)` for `0 ≤ t ≤ 1`, with
`h(0) = h(1) = 0` (p. 12). Mathlib's `Real.binEntropy` uses the natural logarithm. -/
def h (t : ℝ) : ℝ := Real.binEntropy t / Real.log 2

/-- The Boolean cube `{−1, 1}^n`; the coordinate value `true` encodes `−1`, `false` encodes `+1`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The sign `±1` encoded by a Boolean coordinate: `sgn true = −1`, `sgn false = 1`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- Coordinatewise multiplication `x ⊙ t` of two sign vectors (`(x ⊙ t)_i = x_i t_i`): in the Boolean
encoding it is coordinatewise `xor`. -/
def odot {n : ℕ} (x t : Cube n) : Cube n := fun i => xor (x i) (t i)

/-- The weight `wt(t) = #{i : t_i = −1}` of a sign vector (p. 14). -/
def wt {n : ℕ} (t : Cube n) : ℕ := (Finset.univ.filter fun i => t i = true).card

/-- The Hamming ball `B(x, r) = {y : d_H(x, y) ≤ r}` (p. 14). -/
def ball {n : ℕ} (x : Cube n) (r : ℕ) : Finset (Cube n) :=
  Finset.univ.filter fun y => hammingDist x y ≤ r

/-- The restricted Hamming ball
`B_L(x, r) = {y : {i : x_i ≠ y_i} ⊆ L, d_H(x, y) ≤ r}` (p. 17). -/
def restrictedBall {n : ℕ} (L : Finset (Fin n)) (x : Cube n) (r : ℕ) : Finset (Cube n) :=
  Finset.univ.filter fun y => (∀ i, x i ≠ y i → i ∈ L) ∧ hammingDist x y ≤ r

/-- The minimum value `H_min = min_x H(x)` of an objective on the cube. -/
def Hmin {n : ℕ} (H : Cube n → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty H

/-- The threshold set `T_η = {x : H(x) ≤ (1 − η) H_min}` (pp. 10, 12, 16). -/
def thresholdSet {n : ℕ} (H : Cube n → ℝ) (η : ℝ) : Finset (Cube n) :=
  Finset.univ.filter fun x => H x ≤ (1 - η) * Hmin H

/-- A function `f : ℕ → ℝ` is `o(n)`: `f(n)/n → 0` as `n → ∞`. -/
def IsLittleON (f : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (nhds 0)

/-- `Z` is a source of independent uniform samples of the finite set `α` on the probability space
`(Ω, P)`: every `Z i` is a random variable with the uniform law on `α`, and the family is
mutually independent. -/
def IsUniformSource {ι α Ω : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace Ω]
    (P : Measure Ω) (Z : ι → Ω → α) : Prop :=
  (∀ i, Measurable (Z i)) ∧ iIndepFun Z P ∧ ∀ i, P.map (Z i) = uniformOn (Set.univ : Set α)

end ShortPathDequant


