-- Prove2me | Definitions.hex_cc.hex_be.Def_MOP_CTLNGrowth
-- name    : MOP_CTLNGrowth
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T09:51:12.825892+00:00
-- url     : https://prove2.me/theorems/ccbede30-5fc1-5348-8bfb-cb3b388e3b87

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
open Filter
open scoped BigOperators

namespace MindUploadOpen.CTLNGrowth

abbrev NonEdgeMatrix (n : ℕ) := Fin n → Fin n → Bool

def systemMatrix {n : ℕ} (B : NonEdgeMatrix n) (ε δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i = j then 1 else if B i j then 1 + δ else 1 - ε

def Legal (ε δ : ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ ε < δ / (δ + 1)

def inhibitionRatio (ε δ : ℝ) : ℝ :=
  δ * (1 - ε) / ε

def Nondegenerate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty →
    (Matrix.det (fun i j : s ↦ A i.val j.val) ≠ 0) ∧
    ∀ k : s, Matrix.det (fun i j : s ↦
      if j = k then (1 : ℝ) else A i.val j.val) ≠ 0

def PositiveStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧
    ∀ i : Fin n, (∑ j : Fin n, (A i j : ℂ) * v j) = z * v i) →
    0 < z.re

def HasStableFullSupport {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  PositiveStable A ∧ ∃ x : Fin n → ℝ,
    (∀ i, 0 < x i) ∧ ∀ i, (∑ j : Fin n, A i j * x j) = 1

def Witness (n : ℕ) (q : ℝ) : Prop :=
  1 < q ∧ ∃ B : NonEdgeMatrix n,
    (∀ i, B i i = false) ∧ (∃ i j, B i j = true) ∧
    ∃ ε δ : ℝ, Legal ε δ ∧ inhibitionRatio ε δ = q ∧
    Nondegenerate (systemMatrix B ε δ) ∧
    HasStableFullSupport (systemMatrix B ε δ)

def threshold (n : ℕ) : ℝ :=
  sSup ({1} ∪ {q : ℝ | Witness n q})

end MindUploadOpen.CTLNGrowth


