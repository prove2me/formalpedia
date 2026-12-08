-- Prove2me | Definitions.hex_a5.hex_2d.Def_ExpProductFormula_TimeOrdered
-- name    : ExpProductFormula_TimeOrdered
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:38.387361+00:00
-- url     : https://prove2.me/theorems/a52d83ab-f6e8-5f08-965e-a7266bc3e198
-- title:
--   Propagator (time-ordered exponential), the ordered product (58) and the approximants G₁, G₂, G₄ (Sect. 4)
-- statement:
--   Definitions of Sect. 4 (pp. 9–10) for a complex normed algebra and a time-dependent generator $H(t)=A(t)+B(t)$. `IsPropagator H U` says $U(t_2,t_1)=T\exp(-i\int_{t_1}^{t_2}H(s)ds)$ (51): $U(t_1,t_1)=1$ and $\partial_{t_2}U(t_2,t_1)=-iH(t_2)U(t_2,t_1)$ (the Schrödinger equation $i\partial_tU=HU$). The ordered product $e^{-i(\Delta t/n)H(t+\Delta t)}e^{-i(\Delta t/n)H(t+(n-1)\Delta t/n)}\cdots e^{-i(\Delta t/n)H(t+\Delta t/n)}$ of (58), later times to the left. $G_1=e^{-i\Delta tA(t+\Delta t)}e^{-i\Delta tB(t+\Delta t)}$ (52); $G_2=e^{-(i/2)\Delta tA(t+\Delta t/2)}e^{-i\Delta tB(t+\Delta t/2)}e^{-(i/2)\Delta tA(t+\Delta t/2)}$ (53); the block $e^{-(i/2)c\Delta tA(\tau)}e^{-ic\Delta tB(\tau)}e^{-(i/2)c\Delta tA(\tau)}$ and $G_4$ of (63), five blocks at times $t+(2-s_2)\Delta t/2$, $t+(2-3s_2)\Delta t/2$, $t+\Delta t/2$, $t+3s_2\Delta t/2$, $t+s_2\Delta t/2$ with coefficients $s_2,s_2,1-4s_2,s_2,s_2$.
--
--   **Formalization Note** The middle block of $G_4$ has coefficient $1-4s_2$ as in the first form of (63) and in (43); the printed explicit form shows $s_2$ (a typo, see Eq. (63)).
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Sect. 4, Eqs. (50)–(63), pp. 9–10

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

/-!
# The time-ordered exponential and its product approximants

Hatano and Suzuki, arXiv:math-ph/0506007v1, Sect. 4, Eqs. (50)–(63), pp. 9–10.

`𝔸` is a complex normed algebra (complete in every theorem), `H(t) = A(t) + B(t)` a
time-dependent generator. The time-ordered exponential `G(t₂; t₁) = T exp(−i∫_{t₁}^{t₂} H(s)ds)`
of Eq. (51) is the propagator of the Schrödinger equation `i ∂_{t₂} G(t₂; t₁) = H(t₂) G(t₂; t₁)`,
`G(t₁; t₁) = 1`; `IsPropagator H U` says that `U t₂ t₁` is this propagator. Later times stand to
the left in every ordered product.
-/

noncomputable section

namespace ExpProductFormula

open NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- `U t₂ t₁ = T exp(−i∫_{t₁}^{t₂} H(s) ds)` (Eq. (51)): for every `t₁`, `U t₁ t₁ = 1` and
`t₂ ↦ U t₂ t₁` solves `∂_{t₂} U = −i H(t₂) U`. -/
def IsPropagator (H : ℝ → 𝔸) (U : ℝ → ℝ → 𝔸) : Prop :=
  ∀ t₁ : ℝ, U t₁ t₁ = 1 ∧
    ∀ t₂ : ℝ, HasDerivAt (fun τ => U τ t₁) (-(Complex.I • (H t₂ * U t₂ t₁))) t₂

/-- The ordered product of Eq. (58) (p. 9),
`e^{−i(Δt/n)H(t+Δt)} e^{−i(Δt/n)H(t+(n−1)Δt/n)} ⋯ e^{−i(Δt/n)H(t+Δt/n)}`:
factor `k = 0, …, n − 1` (leftmost first) is `exp(−i(Δt/n) H(t + (n − k)Δt/n))`. -/
def orderedProduct (H : ℝ → 𝔸) (t Δt : ℝ) (n : ℕ) : 𝔸 :=
  (List.ofFn fun k : Fin n =>
    exp ((-(Complex.I * ((Δt / n : ℝ) : ℂ))) • H (t + ((n - (k : ℕ) : ℕ) : ℝ) * Δt / n))).prod

/-- `G₁(t + Δt; t) = e^{−iΔtA(t+Δt)} e^{−iΔtB(t+Δt)}` of Eq. (52) (p. 9). -/
def G1 (A B : ℝ → 𝔸) (t Δt : ℝ) : 𝔸 :=
  exp ((-(Complex.I * (Δt : ℂ))) • A (t + Δt)) * exp ((-(Complex.I * (Δt : ℂ))) • B (t + Δt))

/-- `G₂(t + Δt; t) = e^{−(i/2)ΔtA(t+Δt/2)} e^{−iΔtB(t+Δt/2)} e^{−(i/2)ΔtA(t+Δt/2)}` of Eq. (53). -/
def G2 (A B : ℝ → 𝔸) (t Δt : ℝ) : 𝔸 :=
  exp ((-(Complex.I * ((Δt / 2 : ℝ) : ℂ))) • A (t + Δt / 2)) *
    exp ((-(Complex.I * (Δt : ℂ))) • B (t + Δt / 2)) *
    exp ((-(Complex.I * ((Δt / 2 : ℝ) : ℂ))) • A (t + Δt / 2))

/-- One block of Eq. (63) (p. 10):
`e^{−(i/2)cΔtA(τ)} e^{−icΔtB(τ)} e^{−(i/2)cΔtA(τ)}`. -/
def blk (A B : ℝ → 𝔸) (c τ Δt : ℝ) : 𝔸 :=
  exp ((-(Complex.I * ((c * Δt / 2 : ℝ) : ℂ))) • A τ) *
    exp ((-(Complex.I * ((c * Δt : ℝ) : ℂ))) • B τ) *
    exp ((-(Complex.I * ((c * Δt / 2 : ℝ) : ℂ))) • A τ)

/-- The fourth-order approximant `G₄(t + Δt; t)` of Eq. (63) (p. 10), second (explicit) form,
with the middle block's coefficient `1 − 4s₂` (as in the first form of (63) and in (43)) and the
time arguments `t + (2−s₂)Δt/2`, `t + (2−3s₂)Δt/2`, `t + Δt/2`, `t + 3s₂Δt/2`, `t + s₂Δt/2`. -/
def G4 (A B : ℝ → 𝔸) (t Δt : ℝ) : 𝔸 :=
  blk A B s2 (t + (2 - s2) * Δt / 2) Δt * blk A B s2 (t + (2 - 3 * s2) * Δt / 2) Δt *
    blk A B (1 - 4 * s2) (t + Δt / 2) Δt * blk A B s2 (t + 3 * s2 * Δt / 2) Δt *
    blk A B s2 (t + s2 * Δt / 2) Δt

end ExpProductFormula


