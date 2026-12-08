-- Prove2me | Definitions.hex_b7.hex_82.Def_WSSRobust_RandomNoise
-- name    : WSSRobust_RandomNoise
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:05.005351+00:00
-- url     : https://prove2.me/theorems/b7824a94-7693-5a2a-9a96-8c41d490bfb6
-- title:
--   Randomly drawn product noise, the noise average $\rho^E_i$, unbiasedness (Definition 23) and the conditional centre $\hat\mu$
-- statement:
--   - A **random product input** is a family $\rho_1,\dots,\rho_n$ of random $d\times d$ matrices on a probability space. The family is measurable and mutually independent, and its members are states almost surely. These are the copies $\rho_i=E_i(\rho)$ delivered by mutually independent random channels.
--   - It is **admissible** if $T(\rho_i,\rho)\le\varepsilon$ for all $i$ almost surely.
--   - The **realised input** is $\rho_1\otimes\cdots\otimes\rho_n$, and the joint expectation is $\mathbb E_{\rm noise}\mathbb E_{\rm meas}[F]=\mathbb E_{\rm noise}[\mathbb E^{\rho_1\otimes\cdots\otimes\rho_n}_{\rm meas}[F]]$.
--   - The **noise average** $\rho^E_i=\mathbb E_{\rm noise}[\rho_i]$ (eq. (32)). The noise is **unbiased** if $\rho^E_i=\rho$ for every $i$ (Definition 23).
--   - The **conditional centre** is $\hat\mu_j=\mathbb E^{\rho_1\otimes\cdots\otimes\rho_n}_{\rm meas}[\lambda_j/n]$ (eq. (59)).
--
--   **Formalization Note** The noise enters every statement only through the random copies, so random states are modelled directly; any family of states is realised by replacement channels. Matrices are maps `Fin d → Fin d → ℂ` with the product σ-algebra. Expectations are Bochner integrals. Their integrands are measurable and bounded, being polynomials in the entries of almost-sure states.
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, §4.7 (p. 14, eqs. (32)–(33)), Definition 23 (p. 15), Appendix B.3 (p. 26, eq. (59))

import Mathlib
import Definitions.hex_80.hex_07.Def_WSSRobust_Basic

noncomputable section

open scoped Matrix
open MeasureTheory ProbabilityTheory

/-!
# Randomly drawn product noise

Visnevskyi–Mančinska, arXiv:2610.03582v3, §4.7 (p. 14, eqs. (32)–(33)), Definition 23 (p. 15)
and Appendix B.3 (p. 26, eq. (59)).

The copies `ρ_i = E_i(ρ)` delivered by mutually independent random channels are mutually
independent random states; the noise enters every statement only through them. A random product
input is a family of `n` random `d × d` matrices on a probability space, measurable and mutually
independent, that are states almost surely. Matrices are taken as maps `Fin d → Fin d → ℂ` for
the product σ-algebra and converted with `Matrix.of`.
-/

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

variable {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}

/-- §4.7, p. 14: `ρ_1, …, ρ_n` are mutually independent random states: measurable, independent
under `P`, and states almost surely. -/
def IsRandomProductInput (P : Measure Ω) (ρs : Fin n → Ω → Fin d → Fin d → ℂ) : Prop :=
  (∀ i, Measurable (ρs i)) ∧ iIndepFun ρs P ∧
    ∀ᵐ ω ∂P, ∀ i, IsDensityMatrix (Matrix.of (ρs i ω))

/-- §4.7, p. 14: randomly drawn admissible product noise: the random copies are admissible almost
surely, `T(ρ_i, ρ) ≤ ε` for every `i`. -/
def IsAdmissibleRandomNoise (P : Measure Ω) (ρs : Fin n → Ω → Fin d → Fin d → ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ) : Prop :=
  IsRandomProductInput P ρs ∧ ∀ᵐ ω ∂P, ∀ i, traceDist (Matrix.of (ρs i ω)) ρ ≤ ε

/-- The realised input `ρ_1(ω) ⊗ ⋯ ⊗ ρ_n(ω)`. -/
def realizedInput (ρs : Fin n → Ω → Fin d → Fin d → ℂ) (ω : Ω) : Op d n :=
  prodState fun i => Matrix.of (ρs i ω)

/-- §4.7, p. 14: the joint expectation `E_noise E_meas[F(λ)] = E_noise[E^{ρ_1 ⊗ ⋯ ⊗ ρ_n}_meas[F]]`
(Bochner integral; the integrand is measurable and bounded for a random product input). -/
def jointExp (P : Measure Ω) (ρs : Fin n → Ω → Fin d → Fin d → ℂ)
    (F : Partition d n → ℝ) : ℝ :=
  ∫ ω, expMeas (realizedInput ρs ω) F ∂P

/-- §4.7, p. 14, eq. (32): the noise-averaged copy `ρ^E_i = E_noise[ρ_i]` (entrywise). -/
def noiseAverage (P : Measure Ω) (ρs : Fin n → Ω → Fin d → Fin d → ℂ) (i : Fin n) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ∫ ω, ρs i ω a b ∂P

/-- Definition 23, p. 15: the random product noise is unbiased if `ρ^E_i = ρ` for every `i`. -/
def IsUnbiased (P : Measure Ω) (ρs : Fin n → Ω → Fin d → Fin d → ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i, noiseAverage P ρs i = ρ

/-- Appendix B.3, p. 26, eq. (59): the conditional centre
`µ̂_j = E^{ρ_1 ⊗ ⋯ ⊗ ρ_n}_meas[λ_j/n] = Tr[O_{λ_j/n}(ρ_1 ⊗ ⋯ ⊗ ρ_n)]`, a random vector through the
`ρ_i`. -/
def conditionalCentre (ρs : Fin n → Ω → Fin d → Fin d → ℂ) (ω : Ω) (j : Fin d) : ℝ :=
  expMeas (realizedInput ρs ω) (fun lam => estimate lam j)

end WSSRobust


