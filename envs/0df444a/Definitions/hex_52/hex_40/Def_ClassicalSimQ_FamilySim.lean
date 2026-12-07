-- Prove2me | Definitions.hex_52.hex_40.Def_ClassicalSimQ_FamilySim
-- name    : ClassicalSimQ_FamilySim
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:27.029707+00:00
-- url     : https://prove2.me/theorems/52408b21-125c-5f0b-8a91-70775113c9c7
-- title:
--   Simulations of binary rank-one families (prepare-and-measure and Bell)
-- statement:
--   **Prepare-and-measure family.** Alice prepares a pure state $P_x$, $x\in\mathbb{CP}^{n-1}$, and Bob measures $M_y=\{P_y,\mathbb 1_n-P_y\}$. An exact simulation with message dimension $d_C$ consists of a probability space $(\Lambda,\Sigma_\Lambda,\mu)$, an encoder $p_A(c\mid x,\lambda)$ and a decoder $p_B(b\mid y,c,\lambda)$, $b\in\{0,1\}$, nonnegative, normalised and jointly measurable in $(x,\lambda)$ resp. $(y,\lambda)$, with
--   $$
--   \int_\Lambda\sum_c p_A(c\mid x,\lambda)\,p_B(0\mid y,c,\lambda)\,d\mu=|\langle x|y\rangle|^2,\qquad \int_\Lambda\sum_c p_A(c\mid x,\lambda)\,p_B(1\mid y,c,\lambda)\,d\mu=1-|\langle x|y\rangle|^2
--   $$
--   for all rays $x,y$.
--
--   **Bell family.** For a state $\rho$ on $\mathbb C^d\otimes\mathbb C^d$ and binary measurements $M^A_x$, $M^B_y$ indexed by $x,y\in\mathbb{CP}^3$, an exact one-way simulation consists of responses $p_A(a,c\mid x,\lambda)$ and $p_B(b\mid y,c,\lambda)$, nonnegative, normalised over $(a,c)$ resp. $b$, jointly measurable, with $\operatorname{tr}[\rho(M^A_{x,a}\otimes M^B_{y,b})]=\int\sum_c p_A(a,c\mid x,\lambda)p_B(b\mid y,c,\lambda)\,d\mu$ for all $x,y,a,b$. The family of Eq. (256) is
--   $$
--   M^A_x=\{P_{\bar x},\mathbb 1-P_{\bar x}\},\qquad M^B_y=\{P_y,\mathbb 1-P_y\},
--   $$
--   with $\bar x$ the entrywise complex conjugate in the computational basis; for $d\ge4$ the projectors are placed on the coordinate subspace $\operatorname{span}\{|0\rangle,\dots,|3\rangle\}$ of $\mathbb C^d$ and complements are taken with respect to $\mathbb 1_d$.
--
--   These restricted scenarios are where the impossibility (Theorem C.5, Corollary C.6) and the qutrit protocol (Eq. (386)) live.
--
--   **Formalization Note** Responses are indexed by rays (rank-one projectors, Borel σ-algebra). Any simulation in the sense of Definition A.1 or A.3 restricted to the family gives such responses, because rays map continuously to the corresponding states and POVMs. `embed4 d` is $P\mapsto\iota P\iota^\dagger$ for the coordinate isometry $\iota:\mathbb C^4\to\mathbb C^d$; outcomes are `Fin 2`.
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, App. B.2, p. 17, Eqs. (70)-(73); App. C.3, p. 36, Eq. (256); proof of Corollary C.6, p. 38; App. D.1, p. 41, Eqs. (299)-(300)

import Mathlib
import Definitions.hex_b2.hex_60.Def_ClassicalSimQ_Ray

open MeasureTheory Matrix
open scoped Kronecker

namespace ClassicalSimQ

universe u

/-!
# Simulations of parametrised binary rank-one families (Eqs. (70)–(73), (256), (299))

de Gois, Santos and Vieira, arXiv:2609.04182v1, App. B.2 (p. 17), App. C.3 (pp. 36–38),
App. D.1 (p. 41).

**Prepare-and-measure.** Alice prepares the pure state `P_x`, `x ∈ ℂP^{n-1}`, Bob performs
`M_y = {P_y, 1_n − P_y}` (outcome `0` ↦ `P_y`), so `p_Q(0 | x, y) = f(x, y)` and
`p_Q(1 | x, y) = 1 − f(x, y)` (Eqs. (71)–(73), (299)–(300)). A `RayFamilySim n dC` is an exact
simulation of these statistics with message dimension `dC`: a probability space, an encoder
`p_A(c | x, λ)` and a decoder `p_B(b | y, c, λ)`, nonnegative, normalised, jointly measurable in
`(x, λ)` resp. `(y, λ)`, with `∫ ∑_c p_A(c | x, λ) p_B(b | y, c, λ) dμ = tr(P_x M_{y,b})` for
`b ∈ {0, 1}`.

**Bell family.** For a state `ρ` on `ℂ^d ⊗ ℂ^d` and two families of binary measurements
`M^A_x`, `M^B_y` indexed by rays `x, y ∈ ℂP³`, a `FamilyBellSim` is an exact one-way simulation
(Eq. (65) restricted to the family): responses `p_A(a, c | x, λ)`, `p_B(b | y, c, λ)`,
nonnegative, normalised over `(a, c)` resp. `b`, jointly measurable, with
`tr[ρ (M^A_{x,a} ⊗ M^B_{y,b})] = ∫ ∑_c p_A(a, c | x, λ) p_B(b | y, c, λ) dμ` for all `x, y, a, b`.

The family of Eq. (256) is `M^A_x = {P_x̄, 1 − P_x̄}`, `M^B_y = {P_y, 1 − P_y}` with `x̄` the
entrywise complex conjugate in the computational basis (`P_x̄ = conj(P_x)`); for `d ≥ 4` it is
embedded into `ℂ^d` through the coordinate isometry `ℂ⁴ → span{|0⟩, …, |3⟩} ⊆ ℂ^d`, with the
complementary effects taken with respect to `1_d` (proof of Corollary C.6, p. 38).

**Formalization Note.** Responses are indexed by rays (rank-one projectors) with the Borel
σ-algebra, and measurability is joint in (ray, `λ`). Any Definition A.1 / A.3 simulation
restricted to the family yields such responses, because the maps from rays to the corresponding
states and POVMs are continuous. Outcomes `{0, 1}` are `Fin 2`; `Λ` lives in universe `u`.
-/

/-- An exact simulation, with message dimension `dC`, of pure states `P_x` and binary rank-one
projective measurements `{P_y, 1_n − P_y}` on `ℂ^n` (Eqs. (71)–(73), (299)–(300)). -/
structure RayFamilySim (n dC : ℕ) : Type (u + 1) where
  Λ : Type u
  [mΛ : MeasurableSpace Λ]
  μ : Measure Λ
  [isProb : IsProbabilityMeasure μ]
  /-- Encoder `p_A(c | x, λ)`. -/
  pA : Fin dC → Ray n → Λ → ℝ
  /-- Decoder `p_B(b | y, c, λ)`. -/
  pB : Fin 2 → Ray n → Fin dC → Λ → ℝ
  pA_nonneg : ∀ c x l, 0 ≤ pA c x l
  pA_sum : ∀ x l, ∑ c, pA c x l = 1
  pB_nonneg : ∀ b y c l, 0 ≤ pB b y c l
  pB_sum : ∀ y c l, ∑ b, pB b y c l = 1
  pA_meas : ∀ c, Measurable (fun q : Ray n × Λ => pA c q.1 q.2)
  pB_meas : ∀ b c, Measurable (fun q : Ray n × Λ => pB b q.1 c q.2)
  /-- Exact reproduction of `tr(P_x M_{y,b})`, i.e. `f(x, y)` for `b = 0` and `1 − f(x, y)` for
  `b = 1`. -/
  exact : ∀ (x y : Ray n) (b : Fin 2),
    (x.1 * binMeas y.1 b).trace = ((∫ l, ∑ c, pA c x l * pB b y c l ∂μ : ℝ) : ℂ)

attribute [instance] RayFamilySim.mΛ RayFamilySim.isProb

/-- The coordinate isometric embedding `P ↦ ι P ι†` of `4 × 4` matrices into `d × d` matrices,
`ι : ℂ⁴ → span{|0⟩, |1⟩, |2⟩, |3⟩} ⊆ ℂ^d` (for `d = 4` it is the identity). -/
def embed4 (d : ℕ) (P : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if h : (i : ℕ) < 4 ∧ (j : ℕ) < 4 then P ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Alice's family `M^A_x = {P_x̄, 1_d − P_x̄}` of Eq. (256), embedded in `ℂ^d`: `P_x̄` is the
entrywise complex conjugate of `P_x`. -/
def aliceFam (d : ℕ) (x : Ray 4) : Fin 2 → Matrix (Fin d) (Fin d) ℂ :=
  binMeas (embed4 d (x.1.map star))

/-- Bob's family `M^B_y = {P_y, 1_d − P_y}` of Eq. (256), embedded in `ℂ^d`. -/
def bobFam (d : ℕ) (y : Ray 4) : Fin 2 → Matrix (Fin d) (Fin d) ℂ :=
  binMeas (embed4 d y.1)

/-- An exact one-way classical simulation, with message dimension `dC`, of the local statistics
of `ρ` under the binary families `MA x`, `MB y` (`x, y ∈ ℂP³`): Eq. (65) restricted to the
family. -/
structure FamilyBellSim (d dC : ℕ) (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (MA MB : Ray 4 → Fin 2 → Matrix (Fin d) (Fin d) ℂ) : Type (u + 1) where
  Λ : Type u
  [mΛ : MeasurableSpace Λ]
  μ : Measure Λ
  [isProb : IsProbabilityMeasure μ]
  /-- Alice's responses `p_A(a, c | x, λ)`. -/
  pA : Fin 2 → Fin dC → Ray 4 → Λ → ℝ
  /-- Bob's responses `p_B(b | y, c, λ)`. -/
  pB : Fin 2 → Ray 4 → Fin dC → Λ → ℝ
  pA_nonneg : ∀ a c x l, 0 ≤ pA a c x l
  pA_sum : ∀ x l, ∑ a, ∑ c, pA a c x l = 1
  pB_nonneg : ∀ b y c l, 0 ≤ pB b y c l
  pB_sum : ∀ y c l, ∑ b, pB b y c l = 1
  pA_meas : ∀ a c, Measurable (fun q : Ray 4 × Λ => pA a c q.1 q.2)
  pB_meas : ∀ b c, Measurable (fun q : Ray 4 × Λ => pB b q.1 c q.2)
  /-- Exact reproduction of `tr[ρ (M^A_{x,a} ⊗ M^B_{y,b})]`. -/
  exact : ∀ (x y : Ray 4) (a b : Fin 2),
    (ρ * (MA x a ⊗ₖ MB y b)).trace = ((∫ l, ∑ c, pA a c x l * pB b y c l ∂μ : ℝ) : ℂ)

attribute [instance] FamilyBellSim.mΛ FamilyBellSim.isProb

end ClassicalSimQ


