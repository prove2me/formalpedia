-- Prove2me | Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist
-- name    : NotMicrocrypt_Dist
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:08.957268+00:00
-- url     : https://prove2.me/theorems/6c4bb903-425d-516f-9eac-16198a0116ec
-- title:
--   Distributions, qsamples, Bhattacharyya, Hellinger (no factor 1/2), total variation and trace distance (Definitions 3.1-3.4)
-- statement:
--   Finite probability distributions $P:X\to\mathbb R$ ($P\ge0$, $\sum P=1$) and vectors $X\to\mathbb C$ on a finite set $X$. The definitions are as follows.
--
--   - Inner product: $\langle u|v\rangle=\sum_x\overline{u(x)}v(x)$.
--   - Euclidean norm: $\|u\|_2$; a vector is normalized when $\|u\|_2=1$.
--   - Qsample (Definition 3.1): $|P^+\rangle=\sum_z\sqrt{P(z)}|z\rangle$.
--   - Basis distribution (Definition 3.2): $p_\psi(z)=|a(z)|^2$.
--   - Positive-amplitude state (Definition 3.3): $|\psi^+\rangle=\sum_z|a(z)||z\rangle$.
--   - Definition 3.4: $B(P,Q)=\sum_z\sqrt{P(z)Q(z)}$, $H(P,Q)=(\sum_z(\sqrt{P(z)}-\sqrt{Q(z)})^2)^{1/2}$ with no factor $1/2$, and $\mathrm{TV}(P,Q)=\frac12\sum_z|P(z)-Q(z)|$.
--   - Product distributions $P^{\otimes s}$.
--   - Rank-one projectors $|u\rangle\langle u|$.
--   - Trace distance $T(\rho,\sigma)=\frac12\|\rho-\sigma\|_1$, the sum of the absolute eigenvalues of the Hermitian $\rho-\sigma$.
--   - Density matrices and effects $0\le E\le I$.
--   - The spectral norm.
--   - The rising factorial $(x)_m=\prod_{j<m}(x+j)$.
--   - The lexicographically first maximizer over a finite ordered set (Lemma 5.3).
--   - Monomial operators $|x\rangle\mapsto\omega(x)|\pi(x)\rangle$ (Definition 3.7).
--
--   **Formalization Note.** The trace distance is set to $0$ on a non-Hermitian difference. It is only applied to differences of density matrices, which are Hermitian.
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Definitions 3.1-3.4, p. 13; trace distance, p. 12; Definition 3.7, p. 14

import Mathlib

/-!
# Distributions, qsamples and distances (Definitions 3.1-3.4)

Gulati, Khurana, Tomer, *How Not to Build Microcrypt*, arXiv:2609.30253v1, §3, pp. 12-13.

Conventions. A probability distribution on a finite set `X` is a function `P : X → ℝ` with
nonnegative values summing to `1` (`IsDist`). A (not necessarily normalized) vector of `ℂ^X` is a
function `X → ℂ`; `⟨u|v⟩ = Σ_x conj(u x) · v x` is conjugate-linear in its first argument.
-/

noncomputable section

open scoped BigOperators ComplexOrder

namespace NotMicrocrypt

variable {X : Type} [Fintype X]

/-- `P` is a probability distribution on the finite set `X`. -/
def IsDist (P : X → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- The inner product `⟨u|v⟩ = Σ_x conj(u x) v x` (conjugate-linear in the first argument). -/
def inner (u v : X → ℂ) : ℂ := ∑ x, star (u x) * v x

/-- The Euclidean norm `‖u‖₂ = (Σ_x |u x|²)^{1/2}`. -/
def norm2 (u : X → ℂ) : ℝ := Real.sqrt (∑ x, ‖u x‖ ^ 2)

/-- `u` is a normalized pure state: `‖u‖₂ = 1`. -/
def IsUnitVec (u : X → ℂ) : Prop := ∑ x, ‖u x‖ ^ 2 = 1

/-- **Definition 3.1 (Qsamples)**, p. 13: `|P⁺⟩ = Σ_z √P(z) |z⟩`. -/
def qsample (P : X → ℝ) : X → ℂ := fun z => (Real.sqrt (P z) : ℂ)

/-- **Definition 3.2 (Basis distribution)**, p. 13: `p_ψ(z) = |a(z)|²`. -/
def basisDist (ψ : X → ℂ) : X → ℝ := fun z => ‖ψ z‖ ^ 2

/-- **Definition 3.3 (Positive-amplitude state)**, p. 13: `|ψ⁺⟩ = |p_ψ⁺⟩ = Σ_z |a(z)| |z⟩`. -/
def posAmp (ψ : X → ℂ) : X → ℂ := fun z => (‖ψ z‖ : ℂ)

/-- **Definition 3.4**, p. 13: Bhattacharyya coefficient `B(P, Q) = Σ_z √(P(z) Q(z))`. -/
def bhatt (P Q : X → ℝ) : ℝ := ∑ z, Real.sqrt (P z * Q z)

/-- **Definition 3.4**, p. 13: Hellinger distance `H(P, Q) = (Σ_z (√P(z) − √Q(z))²)^{1/2}`,
**without** a factor `1/2` (so `H² = 2 − 2B` by Lemma 3.5). -/
def hell (P Q : X → ℝ) : ℝ := Real.sqrt (∑ z, (Real.sqrt (P z) - Real.sqrt (Q z)) ^ 2)

/-- **Definition 3.4**, p. 13: total variation distance `TV(P, Q) = ½ Σ_z |P(z) − Q(z)|`. -/
def tv (P Q : X → ℝ) : ℝ := (1 / 2) * ∑ z, |P z - Q z|

/-- The product distribution `P^{⊗s}` on `s`-tuples: `P^{⊗s}(z) = Π_i P(z_i)`. -/
def prodDist (P : X → ℝ) (s : ℕ) : (Fin s → X) → ℝ := fun z => ∏ i, P (z i)

/-- The rank-one density matrix `|u⟩⟨u|`. -/
def proj (u : X → ℂ) : Matrix X X ℂ := Matrix.vecMulVec u (star u)

/-- The rising factorial `(x)_m = Π_{j=0}^{m−1} (x + j)` (Lemma 6.9). -/
def risingFact (x : ℝ) (m : ℕ) : ℝ := ∏ j ∈ Finset.range m, (x + j)

open Classical in
/-- The **lexicographically first maximizer** of `f` over a nonempty finite linearly ordered set
`J`: the least `j` (in the order of `J`) with `f j' ≤ f j` for every `j'` (Lemma 5.3, p. 18). -/
def firstArgmax {J : Type} [Fintype J] [LinearOrder J] [Nonempty J] (f : J → ℝ) : J :=
  (Finset.univ.filter fun j => ∀ j', f j' ≤ f j).min' (by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact ⟨j, by simpa using fun j' => hj j' (Finset.mem_univ _)⟩)

variable [DecidableEq X]

/-- **Monomial operator** `|x⟩ ↦ ω(x)|π(x)⟩` (Definition 3.7 when `|ω| = 1`). -/
def monomial (π : Equiv.Perm X) (ω : X → ℂ) : Matrix X X ℂ :=
  Matrix.of fun y x => if y = π x then ω x else 0

/-- **Trace distance** (p. 12): `T(ρ, σ) = ½ ‖ρ − σ‖₁`. For a Hermitian difference `ρ − σ` the
trace norm is the sum of the absolute values of its eigenvalues.

**Formalization Note.** The value on a non-Hermitian difference is set to `0`; it is only applied
to differences of density matrices, which are Hermitian. -/
def traceDist (ρ σ : Matrix X X ℂ) : ℝ :=
  if h : (ρ - σ).IsHermitian then (1 / 2) * ∑ i, |h.eigenvalues i| else 0

/-- `ρ` is a density matrix: positive semidefinite with unit trace. -/
def IsDensity (ρ : Matrix X X ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- `E` is an effect (a POVM element): `0 ≤ E ≤ I`. -/
def IsEffect (E : Matrix X X ℂ) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef

/-- The spectral (operator) norm of a square matrix, `‖A‖_op = sup_{‖v‖₂ ≤ 1} ‖A v‖₂`. -/
def opNorm (A : Matrix X X ℂ) : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

end NotMicrocrypt


