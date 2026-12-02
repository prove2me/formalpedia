-- Prove2me | Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
-- name    : Quantum_QuantumEntropy_HaarUnitaryMeasureCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:41:10.18368+00:00
-- url     : https://prove2.me/theorems/b78d9fcb-d304-5a2e-8627-b3a4889900ee
-- title:
--   Haar Unitary Measure Core
-- statement:
--   Definitions and structural lemmas for Haar Unitary Measure Core, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean

import Mathlib.Algebra.Central.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d4.hex_ed.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction_IntegralJensen
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


set_option autoImplicit true
open QuantumState QuantumChannel TensorCFC
open MeasureTheory MeasureTheory.Measure
open GeneralizedPerspectiveFunction
open scoped ComplexOrder TensorProduct
namespace HaarUnitaryCLM
universe u
section CompactHaar
variable {ℋ : Type u} [Qudit ℋ]
lemma norm_coe_unitary_le_one [Nontrivial ℋ] (U : unitary (B ℋ)) :
    ‖(U : B ℋ)‖ ≤ 1 := by
  rw [CStarRing.norm_coe_unitary]
lemma isBounded_unitary [Nontrivial ℋ] :
    Bornology.IsBounded (unitary (B ℋ) : Set (B ℋ)) := by
  rw [Metric.isBounded_iff_subset_ball 0]
  exact ⟨2, fun x hx => by
    simp only [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_coe_unitary_le_one ⟨x, hx⟩) one_lt_two⟩
instance compactSpace_unitary [Nontrivial ℋ] : CompactSpace (unitary (B ℋ)) := by
  have : ProperSpace (B ℋ) := FiniteDimensional.proper ℂ (B ℋ)
  exact isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_unitary isBounded_unitary)
instance locallyCompactSpace_unitary [Nontrivial ℋ] :
    LocallyCompactSpace (unitary (B ℋ)) := by
  haveI : ProperSpace (unitary (B ℋ)) := proper_of_compact
  exact locallyCompact_of_proper
noncomputable def unitaryPC (ℋ : Type u) [Qudit ℋ] [Nontrivial ℋ] :
    TopologicalSpace.PositiveCompacts (unitary (B ℋ)) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩
noncomputable def haarUnitary (ℋ : Type u) [Qudit ℋ] [Nontrivial ℋ] :
    Measure (unitary (B ℋ)) :=
  haarMeasure (unitaryPC ℋ)
instance isHaarMeasure_haarUnitary [Nontrivial ℋ] :
    IsHaarMeasure (haarUnitary ℋ) := by
  unfold haarUnitary
  infer_instance
instance isProbabilityMeasure_haarUnitary [Nontrivial ℋ] :
    IsProbabilityMeasure (haarUnitary ℋ) :=
  ⟨by
    change haarMeasure (unitaryPC ℋ) Set.univ = 1
    have hself : haarMeasure (unitaryPC ℋ) (unitaryPC ℋ : Set _) = 1 := haarMeasure_self
    simpa [unitaryPC] using hself⟩
end CompactHaar
section Measurability
variable {ℋ : Type u} [Qudit ℋ]
end Measurability
section TensorTwirl
variable {ℋ₁ : Type u} {ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
noncomputable def tensorMap (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    (ℋ₁ ⊗[ℂ] ℋ₂) →L[ℂ] (ℋ₁ ⊗[ℂ] ℋ₂) :=
  (TensorProduct.map (A : L ℋ₁) (B : L ℋ₂)).toContinuousLinearMap
noncomputable def traceOutLeft (X : B (ℋ₁ ⊗[ℂ] ℋ₂)) :
    B ℋ₂ :=
  (QuantumChannel.traceOutLeft (X : L (ℋ₁ ⊗[ℂ] ℋ₂))).toContinuousLinearMap
noncomputable def traceOutRight (X : B (ℋ₁ ⊗[ℂ] ℋ₂)) :
    B ℋ₁ :=
  (QuantumChannel.traceOutRight (X : L (ℋ₁ ⊗[ℂ] ℋ₂))).toContinuousLinearMap
end TensorTwirl
end HaarUnitaryCLM


