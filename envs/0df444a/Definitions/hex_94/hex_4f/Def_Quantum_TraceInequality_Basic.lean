-- Prove2me | Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
-- name    : Quantum_TraceInequality_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:53:40.848187+00:00
-- url     : https://prove2.me/theorems/944f0060-274a-5f2d-bc84-8f9231c3e50c
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Basic.lean

import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
set_option autoImplicit true
namespace HansenPedersen
universe u
open CFC
open scoped Topology CStarAlgebra
abbrev L (ℋ : Type u) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] : Type u :=
  ℋ →L[ℂ] ℋ
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
noncomputable abbrev cfcR (f : ℝ → ℝ) (A : L ℋ) : L ℋ :=
  cfc (R := ℝ) (A := L ℋ) (p := IsSelfAdjoint) f A
def OperatorConvexOnInterval (J : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃A B : L ℋ⦄ ⦃t : ℝ⦄,
    IsSelfAdjoint A → IsSelfAdjoint B →
    0 ≤ t → t ≤ 1 →
    spectrum ℝ A ⊆ J → spectrum ℝ B ⊆ J →
    cfcR (ℋ := ℋ) f ((1 - t) • A + t • B) ≤
      (1 - t) • cfcR (ℋ := ℋ) f A + t • cfcR (ℋ := ℋ) f B
open scoped MatrixOrder
end HansenPedersen
open scoped MatrixOrder
namespace HansenPedersen
universe u
open CFC
open scoped Topology CStarAlgebra MatrixOrder
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
namespace MatrixOperatorConvexOnInterval
end MatrixOperatorConvexOnInterval
omit [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
  [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)] in
/-- Jensen-style `H`-operator convexity on an interval for a given complex Hilbert space `K`. -/
def HOperatorConvexOnInterval (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    (J : Set ℝ) (f : ℝ → ℝ) : Prop :=
  OperatorConvexOnInterval (ℋ := K) J f
namespace AllHOperatorMonotoneOnInterval
end AllHOperatorMonotoneOnInterval
namespace AllHOperatorConvexOnInterval
end AllHOperatorConvexOnInterval
namespace AllHOperatorConcaveOnInterval
end AllHOperatorConcaveOnInterval
end HansenPedersen


