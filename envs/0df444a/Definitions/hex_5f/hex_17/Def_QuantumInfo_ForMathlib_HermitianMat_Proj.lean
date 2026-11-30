-- Prove2me | Definitions.hex_5f.hex_17.Def_QuantumInfo_ForMathlib_HermitianMat_Proj
-- name    : QuantumInfo_ForMathlib_HermitianMat_Proj
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:23:08.396132+00:00
-- url     : https://prove2.me/theorems/5f17051f-a8d2-53b8-9ad1-3c5a76ef6cc1
-- title:
--   Hermitian projectors
-- statement:
--   Orthogonal projectors represented as Hermitian matrices, including the support projector and spectral subspace projections.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/QuantumInfo/ForMathlib/HermitianMat/Proj.lean#L1-L537

import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.hex_4c.hex_d4.Def_QuantumInfo_ForMathlib_HermitianMat_Basic
import Definitions.hex_bc.hex_78.Def_QuantumInfo_ForMathlib_HermitianMat_CFC
import Definitions.hex_49.hex_1e.Def_QuantumInfo_ForMathlib_HermitianMat_Inner
import Definitions.hex_b8.hex_26.Def_QuantumInfo_ForMathlib_HermitianMat_NonSingular
import Definitions.hex_4a.hex_b4.Def_QuantumInfo_ForMathlib_HermitianMat_Order
import Definitions.hex_e0.hex_8e.Def_QuantumInfo_ForMathlib_HermitianMat_Reindex
import Definitions.hex_ff.hex_5a.Def_QuantumInfo_ForMathlib_HermitianMat_Trace
import Definitions.hex_17.hex_24.Def_QuantumInfo_ForMathlib_IsMaximalSelfAdjoint
import Definitions.hex_84.hex_02.Def_QuantumInfo_ForMathlib_Matrix
import Definitions.hex_94.hex_56.Def_QuantumInfo_ForMathlib_Misc
import Definitions.hex_57.hex_4f.Def_QuantumInfo_ForMathlib_Tactic_Commutes_Attribute
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.TietzeExtension

/-
Copyright (c) 2025 Leonardo A Lessa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo A Lessa, Alex Meiburg
-/

/-!

# Projectors associated to Hermitian matrices

 * `projector`: The `HermitianMat` that projects onto a given submodule
 * `supportProj`: The `HermitianMat` that projects onto the range (nonzero eigenvalues)
 * `kerProj`: The `HermitianMat` that projects onto the kernel
 * `projLE`: With notation `{A ≤ₚ B}`, `projLE A B` is the projector onto the nonnegative
   eigenspace of `B - A`.
 * `projLT`: With notation `{A <ₚ B}`, `projLT A B` is the projector onto the positive
   eigenspace of `B - A`.
 * Positive and negative part, written `A⁺` and `A⁻`, give the restriction of a HermitianMat
   onto its positive (resp. negative) eigenvalues; equivalently, it's nonnegative (resp.
   nonpositive) eigenvalues.
-/

@[expose] public section

noncomputable section

namespace HermitianMat

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {𝕜 : Type*} [RCLike 𝕜]

variable {ι : Type*} [Fintype ι] (S : Submodule 𝕜 (EuclideanSpace 𝕜 n))

variable (A B : HermitianMat n 𝕜)

open scoped InnerProductSpace

/-- Projector onto the non-negative eigenspace of `B - A`. Accessible by the notation
`{A ≤ₚ B}`, which is scoped to `HermitianMat`. This is the unique maximum operator `P`
such that `P^2 = P` and `P * A * P ≤ P * B * P` in the Loewner order. -/
def projLE (A B : HermitianMat n 𝕜) : HermitianMat n 𝕜 :=
  (B - A).cfc (fun x ↦ if 0 ≤ x then 1 else 0)

/-- Projector onto the positive eigenspace of `B - A`. Accessible by the notation
`{A <ₚ B}`, which is scoped to `HermitianMat`. Compare with `proj_le`. -/
noncomputable def projLT (A B : HermitianMat n 𝕜) : HermitianMat n 𝕜 :=
  (B - A).cfc (fun x ↦ if 0 < x then 1 else 0)

scoped notation "{" A " ≥ₚ " B "}" => projLE B A

scoped notation "{" A " ≤ₚ " B "}" => projLE A B

scoped notation "{" A " >ₚ " B "}" => projLT B A

scoped notation "{" A " <ₚ " B "}" => projLT A B

/-- The positive part of a Hermitian matrix: the projection onto its positive eigenvalues. -/
instance : PosPart (HermitianMat n 𝕜) where
  posPart A := A.cfc (fun x ↦ x ⊔ 0)

/-- The negative part of a Hermitian matrix: the projection onto its negative eigenvalues. -/
instance : NegPart (HermitianMat n 𝕜) where
  negPart A := A.cfc (fun x ↦ -x ⊔ 0)

lemma posPart_eq_cfc_max : A⁺ = A.cfc (fun x ↦ x ⊔ 0) := by
  rfl

lemma negPart_eq_cfc_min : A⁻ = A.cfc (fun x ↦ -x ⊔ 0) := by
  rfl

lemma posPart_eq_cfc_ite : A⁺ = A.cfc (fun x ↦ if 0 ≤ x then x else 0) := by
  simp only [← max_def', posPart_eq_cfc_max]

lemma negPart_eq_cfc_ite : A⁻ = A.cfc (fun x ↦ if x ≤ 0 then -x else 0) := by
  simp only [negPart_eq_cfc_min, max_def]
  congr; ext
  split <;> split <;> grind

/-- The negative part can be equivalently described as the nonpositive part. -/
theorem negPart_eq_cfc_lt : A⁻ = A.cfc (fun x ↦ if x < 0 then -x else 0) := by
  rw [negPart_eq_cfc_ite]
  congr with x
  rcases lt_trichotomy x 0 <;> grind

lemma posPart_add_negPart : A⁺ - A⁻ = A := by
  rw [posPart_eq_cfc_ite, negPart_eq_cfc_lt, ← cfc_sub]
  convert cfc_id A
  ext; dsimp; grind

lemma posPart_nonneg : 0 ≤ A⁺ := by
  rw [posPart_eq_cfc_ite, cfc_nonneg_iff]
  intro; split <;> order

lemma negPart_nonneg : 0 ≤ A⁻ := by
  rw [negPart_eq_cfc_ite, cfc_nonneg_iff]
  intro; split <;> grind


