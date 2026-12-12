-- Prove2me | Definitions.hex_64.hex_d5.Def_MOP_CodeWheels
-- name    : MOP_CodeWheels
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:44:37.890339+00:00
-- url     : https://prove2.me/theorems/64d5ae6e-7459-5d8b-9b20-779b30475a7c
-- title:
--   Wheels in neural codes and intersections of maximal codewords
-- statement:
--   We define the condition that the same four index sets form a wheel across all realizations by open sets in positive finite dimensions. We also define maximal codewords and nonempty intersections of two or more distinct maximal codewords.
-- source:
--   Ruys de Perez, Matusevich, Shiu, Wheels: A new criterion for non-convexity of neural codes, Advances in Applied Mathematics 150 (2023), 102567. https://arxiv.org/html/2108.04995v2 . Continued as conjectures in Ahmed et al. (2025), Remark 3.25: https://arxiv.org/html/2510.20323v1 . Definition 3.1, Assumption 2.1 and Section 2 realization conventions; 2025 Definitions 2.11 and 2.14, Remark 2.6. All sets in an admissible realization are open subsets of the ambient Euclidean space. The extra nonempty spoke-rim condition W(iii)_circle is not imposed.

import Definitions.hex_b8.hex_28.Def_MOP_GoodCoverPaths

noncomputable section

namespace MindUploadOpen.CodeWheels

open MindUploadOpen.ConvexCodes
open MindUploadOpen.GoodCoverPaths

def WheelIn {n d : ℕ} (U : Fin n → Set (Space d))
    (s₁ s₂ s₃ t : Finset (Fin n)) : Prop :=
  let A := region U s₁
  let B := region U s₂
  let C := region U s₃
  let D := region U t
  (A ∩ B = A ∩ B ∩ C) ∧
  (A ∩ C = A ∩ B ∩ C) ∧
  (B ∩ C = A ∩ B ∩ C) ∧
  (A ∩ B ∩ C).Nonempty ∧
  A ∩ B ∩ C ∩ D = ∅ ∧
  ((Convex ℝ D ∧ Convex ℝ (A ∩ D) ∧
      Convex ℝ (B ∩ D) ∧ Convex ℝ (C ∩ D)) →
    ∃ p ∈ A ∩ D, ∃ q ∈ C ∩ D,
      (segment ℝ p q ∩ B ∩ D).Nonempty)

def Wheel {n : ℕ} (C : Code n)
    (s₁ s₂ s₃ t : Finset (Fin n)) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ U : Fin n → Set (Space d),
    (∀ i, IsOpen (U i)) → codeOf U = C → WheelIn U s₁ s₂ s₃ t

def HasWheel {n : ℕ} (C : Code n) : Prop :=
  ∃ s₁ s₂ s₃ t : Finset (Fin n), Wheel C s₁ s₂ s₃ t

def IsMaximalWord {n : ℕ} (C : Code n) (s : Finset (Fin n)) : Prop :=
  s ∈ C ∧ ∀ u ∈ C, s ⊆ u → u = s

def MaxIntersectionFace {n : ℕ} (C : Code n)
    (t : Finset (Fin n)) : Prop :=
  t.Nonempty ∧ ∃ F : Finset (Finset (Fin n)),
    2 ≤ F.card ∧ (∀ s ∈ F, IsMaximalWord C s) ∧
    ∀ i : Fin n, i ∈ t ↔ ∀ s ∈ F, i ∈ s

end MindUploadOpen.CodeWheels


