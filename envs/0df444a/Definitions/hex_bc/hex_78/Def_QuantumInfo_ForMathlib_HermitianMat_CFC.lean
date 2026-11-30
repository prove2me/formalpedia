-- Prove2me | Definitions.hex_bc.hex_78.Def_QuantumInfo_ForMathlib_HermitianMat_CFC
-- name    : QuantumInfo_ForMathlib_HermitianMat_CFC
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:22:43.608676+00:00
-- url     : https://prove2.me/theorems/bc7862ec-27e9-5b82-9d0f-c9c9fc45b8a1
-- title:
--   Functional calculus for Hermitian matrices
-- statement:
--   Applying a real-valued function to a Hermitian matrix by continuous functional calculus, with the corresponding matrix identities.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/QuantumInfo/ForMathlib/HermitianMat/CFC.lean#L1-L1438

import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.hex_4c.hex_d4.Def_QuantumInfo_ForMathlib_HermitianMat_Basic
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
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-! Matrix operations on HermitianMats with the CFC -/

@[expose] public section

namespace HermitianMat

noncomputable section CFC

variable {d d₂ 𝕜 : Type*} [Fintype d] [DecidableEq d] [Fintype d₂] [DecidableEq d₂] [RCLike 𝕜]

variable {X : Type*} [TopologicalSpace X]

variable (A : HermitianMat d 𝕜) (f : ℝ → ℝ) (g : ℝ → ℝ) (q r : ℝ)

omit [Fintype d] [DecidableEq d] in
@[aesop safe apply (rule_sets := [CStarAlgebra])]
lemma isSelfAdjoint : IsSelfAdjoint A.mat := by
  exact A.H

@[fun_prop]
lemma continuousOn_finite {α β : Type*} (f : α → β) (S : Set α)
    [TopologicalSpace α] [TopologicalSpace β] [T1Space α] [Finite S] : ContinuousOn f S := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_of_discreteTopology

protected def cfc : HermitianMat d 𝕜 :=
  ⟨cfc f A.mat, cfc_predicate _ _⟩

lemma cfc_eq : A.cfc f = ⟨cfc f A.mat, cfc_predicate f A.mat⟩ := by
  rfl

@[simp]
lemma mat_cfc : (A.cfc f).mat = _root_.cfc f A.mat := by
  rfl

lemma cfc_eigenvalues (A : HermitianMat d 𝕜) :
    ∃ (e : d ≃ d), (A.cfc f).H.eigenvalues = f ∘ A.H.eigenvalues ∘ e :=
  A.H.cfc_eigenvalues f

/-! Here we give HermitianMat versions of many cfc theorems, like `cfc_id`, `cfc_sub`, `cfc_comp`,
etc. We need these because (as above) `HermitianMat.cfc` is different from `_root_.cfc`. -/

@[simp]
nonrec lemma cfc_id : A.cfc id = A := by
  simpa [HermitianMat.ext_iff] using cfc_id ℝ A.mat

nonrec lemma cfc_sub : A.cfc (f - g) = A.cfc f - A.cfc g := by
  ext1; exact cfc_sub ..

set_option backward.isDefEq.respectTransparency false in
lemma cfc_nonneg_iff : 0 ≤ A.cfc f ↔ ∀ i, 0 ≤ f (A.H.eigenvalues i) := by
  open MatrixOrder in
  rw [cfc_eq, ← Subtype.coe_le_coe, ZeroMemClass.coe_zero]
  rw [_root_.cfc_nonneg_iff f A.mat, A.H.spectrum_real_eq_range_eigenvalues]
  grind

set_option backward.isDefEq.respectTransparency false in
lemma cfc_nonSingular (hf : ∀ i, f (A.H.eigenvalues i) ≠ 0) : NonSingular (A.cfc f) := by
  rw [nonSingular_iff_eigenvalue_ne_zero]
  obtain ⟨e, he⟩ := cfc_eigenvalues f A
  simpa [he] using fun i ↦ hf (e i)

end CFC


