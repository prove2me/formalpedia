-- Prove2me | Definitions.hex_fc.hex_b1.Def_HiddenCodeSampling_Basic
-- name    : HiddenCodeSampling_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:20.438068+00:00
-- url     : https://prove2.me/theorems/fcb1a8e5-fd88-5c37-8dc5-318b7d001e31
-- title:
--   Binary vectors, Hamming weight, signs and uniform averages
-- statement:
--   Throughout the mission all binary arithmetic is over $\mathbb F_2$. For a binary vector $v$ indexed by a finite set, the **Hamming weight** $|v|=\mathrm{wt}(v)$ is the number of nonzero coordinates, and the inner product is $u\cdot v=\sum_i u_iv_i\in\mathbb F_2$. For a bit $b$ we write $(-1)^b\in\{\pm1\}$, and a sign $s\in\{+1,-1\}$ is an element of the unit group $\mathbb Z^\times$.
--
--   Every probability in the mission is over a finite uniform space (random Boolean functions, random matrices, random invertible matrices). The uniform average of a real function $g$ on a finite set $\alpha$ is
--
--   $$
--   \mathbb E_{a\sim\alpha}[g(a)]=\frac1{|\alpha|}\sum_{a\in\alpha}g(a),
--   $$
--
--   and $\mathbf 1[P]$ denotes the indicator of a proposition $P$.
--
--   These are the shared conventions of Section 2.1 of the paper.
--
--   **Formalization Note** Binary vectors are functions `ι → ZMod 2`; `chi b` is $(-1)^b$, `pm s` the real value of a sign, `unifAvg` the uniform average and `ind` the indicator.
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 2.1, pp. 4-5 (PDF 4-5)

import Mathlib

namespace HiddenCodeSampling

/-!
# Binary vectors, signs and uniform averages

Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, *Efficiently verifiable quantum advantage using
error correction*, arXiv:2510.05262v2, Section 2.1, pp. 4–5 (PDF 4–5): "All binary arithmetic is
over 𝔽₂, including matrix products and inner products"; "its Hamming weight wt(v) is the size of
this set. We also write |v| for its weight."

**Formalization Note.** A binary vector indexed by a finite type `ι` is a function `ι → ZMod 2`.
A sign `±1` (the values of a Boolean function `f : 𝔽₂ⁿ → {+1, −1}`) is an element of `ℤˣ`, whose
two elements are exactly `1` and `−1`. Every probability in the mission is over a finite uniform
space and is written as a uniform average `unifAvg`.
-/

/-- The Hamming weight `wt(v) = |v|`: the number of nonzero coordinates of a binary vector. -/
def wt {ι : Type} [Fintype ι] (v : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- The inner product `u · v = ∑ᵢ uᵢ vᵢ` over `𝔽₂`. -/
def dot {ι : Type} [Fintype ι] (u v : ι → ZMod 2) : ZMod 2 :=
  ∑ i, u i * v i

/-- The sign `(−1)^b` of a bit `b ∈ 𝔽₂`, as a real number. -/
def chi (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

/-- The real value `±1` of a sign `s ∈ ℤˣ = {+1, −1}`. -/
def pm (s : ℤˣ) : ℝ := ((s : ℤ) : ℝ)

/-- The uniform average `|α|⁻¹ ∑_{a ∈ α} g(a)` of a real function on a finite type: the expectation
of `g` under the uniform distribution on `α`. -/
noncomputable def unifAvg {α : Type} [Fintype α] (g : α → ℝ) : ℝ :=
  (∑ a, g a) / (Fintype.card α : ℝ)

open Classical in
/-- The indicator `1[P]` of a proposition, as a real number. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

end HiddenCodeSampling


