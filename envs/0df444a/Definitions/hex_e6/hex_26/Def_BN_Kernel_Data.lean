-- Prove2me | Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
-- name    : BN_Kernel_Data
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:59:05.631349+00:00
-- url     : https://prove2.me/theorems/e626d23e-9c1d-5b25-aaaa-20bfe9848b9b
-- title:
--   Data
-- statement:
--   Definitions and structural lemmas for Data, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit true
namespace BN
open Matrix
open scoped Matrix
noncomputable section
def v (t : ℝ) : Fin 3 → ℝ :=
  ![1, -Real.sqrt 2 * t, t ^ 2]
def b (x : ℝ) : Fin 3 → ℝ :=
  ![x ^ 2, Real.sqrt 2 * x, 1]
def truncSq (ti x : ℝ) : ℝ :=
  (max (x - ti) 0) ^ 2
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
def 𝒜 : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + ∑ i, q i • vecMulVec (v (t i)) (v (t i))
def m (j : ℕ) : ℝ :=
  ∑ i, q i * t i ^ j
def a0 : ℝ :=
  1 + m t q 0
def D2 : ℝ :=
  a0 t q * (1 + 2 * m t q 2) - 2 * m t q 1 ^ 2
def Δ : ℝ :=
  (𝒜 t q).det
def Vvec : Fin 3 → ℝ :=
  𝒜 t q *ᵥ Pi.single 0 1
def h (x : ℝ) : ℝ :=
  ∑ i, q i * truncSq (t i) x
def h1 (x : ℝ) : ℝ :=
  ∑ i, q i * t i * truncSq (t i) x
def bhat (x : ℝ) : Fin 3 → ℝ :=
  b x + ∑ i, (q i * truncSq (t i) x) • v (t i)
def U (γ x : ℝ) : Fin 3 → ℝ :=
  bhat t q x + (h t q x / γ) • Vvec t q
def 𝒦Mat (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  𝒜 t q + (1 / γ) • vecMulVec (Vvec t q) (Vvec t q)
def 𝒦 (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (𝒦Mat t q γ)⁻¹
def N (x : ℝ) : ℝ :=
  Δ t q * ((𝒜 t q)⁻¹ *ᵥ bhat t q x) 2
def P (x : ℝ) : ℝ :=
  a0 t q * x + m t q 1 * x ^ 2 + m t q 1 * h t q x - a0 t q * h1 t q x
def Z (γ x : ℝ) : ℝ :=
  γ * x ^ 2 + (γ + a0 t q) * h t q x
end
end BN


