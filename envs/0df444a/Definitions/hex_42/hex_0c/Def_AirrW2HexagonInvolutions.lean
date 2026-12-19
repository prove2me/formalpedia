-- Prove2me | Definitions.hex_42.hex_0c.Def_AirrW2HexagonInvolutions
-- name    : AirrW2HexagonInvolutions
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:29:26.270133+00:00
-- url     : https://prove2.me/theorems/420c8163-8698-5b31-a5ff-cc27b98e620e
-- title:
--   Self-Adjoint Unitary Involution Quadruples, Tracial Moments $(M_2, M_3)$, Hexagon $H_4$, and $\mathrm{SU}(3)$
-- statement:
--   Finite-dimensional complex matrix definitions (`Matrix (Fin N) (Fin N) ℂ`) of four self-adjoint unitary involutions ($T_i^* = T_i$, $T_i^2 = I_N$), symmetrized normalized tracial moments $M_2(T)$ and $M_3(T)$, the rational hexagon $H_4$, and $\mathrm{SU}(3)$.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-7TJMMEVSNE8VC8N2`](https://airr.science/papers/ARR-2026-7TJMMEVSNE8VC8N2/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-7TJMMEVSNE8VC8N2, https://airr.science/papers/ARR-2026-7TJMMEVSNE8VC8N2/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-7TJMMEVSNE8VC8N2)
  Hexagonal Joint Moment Body of Four Self-Adjoint Unitary Involutions & SU(3) Spectral Deltoid
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

namespace AirrW2HexagonInvolutions

open Matrix

/-- Four `N × N` complex self-adjoint unitary involutions (`T_i^* = T_i`, `T_i^2 = I_N`). -/
structure InvolutionQuad (N : ℕ) where
  T : Fin 4 → Matrix (Fin N) (Fin N) ℂ
  herm : ∀ i : Fin 4, (T i)ᴴ = T i
  invol : ∀ i : Fin 4, T i * T i = 1

/-- Normalized real trace `(1/N) Re Tr(A)` of an `N × N` complex matrix. -/
noncomputable def normReTr {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (A.trace.re) / (N : ℝ)

/-- Symmetrized quadratic tracial moment `M_2(T) = (1/6) ∑_{0 ≤ i < j < 4} τ((T_i T_j)^2)`. -/
noncomputable def momentM2 {N : ℕ} (Q : InvolutionQuad N) : ℝ :=
  (normReTr ((Q.T 0 * Q.T 1) * (Q.T 0 * Q.T 1)) +
   normReTr ((Q.T 0 * Q.T 2) * (Q.T 0 * Q.T 2)) +
   normReTr ((Q.T 0 * Q.T 3) * (Q.T 0 * Q.T 3)) +
   normReTr ((Q.T 1 * Q.T 2) * (Q.T 1 * Q.T 2)) +
   normReTr ((Q.T 1 * Q.T 3) * (Q.T 1 * Q.T 3)) +
   normReTr ((Q.T 2 * Q.T 3) * (Q.T 2 * Q.T 3))) / 6

/-- Symmetrized cubic tracial moment `M_3(T) = (1/4) ∑_{0 ≤ i < j < k < 4} Re τ((T_i T_j T_k)^2)`. -/
noncomputable def momentM3 {N : ℕ} (Q : InvolutionQuad N) : ℝ :=
  (normReTr ((Q.T 0 * Q.T 1 * Q.T 2) * (Q.T 0 * Q.T 1 * Q.T 2)) +
   normReTr ((Q.T 0 * Q.T 1 * Q.T 3) * (Q.T 0 * Q.T 1 * Q.T 3)) +
   normReTr ((Q.T 0 * Q.T 2 * Q.T 3) * (Q.T 0 * Q.T 2 * Q.T 3)) +
   normReTr ((Q.T 1 * Q.T 2 * Q.T 3) * (Q.T 1 * Q.T 2 * Q.T 3))) / 4

/-- The centrally symmetric rational hexagon `H_4 = {(x, y) : |y| ≤ 1, |8x - 3y| ≤ 17/3, |11x - 3y| ≤ 8}`. -/
def InHexagon4 (x y : ℝ) : Prop :=
  |y| ≤ 1 ∧ |8 * x - 3 * y| ≤ 17 / 3 ∧ |11 * x - 3 * y| ≤ 8

/-- Predicate for `H ∈ SU(3)` (`H^* H = I_3` and `det H = 1`). -/
def IsSU3 (H : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  Hᴴ * H = 1 ∧ H.det = 1

end AirrW2HexagonInvolutions


