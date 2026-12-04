-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.mean_of_leafIP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:50:51.801915+00:00
-- url     : https://prove2.me/submissions/b074af53-1030-4387-aae2-1f5941e8a236

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Theorems.hex_27.hex_e1.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_infinitePlaceBound_iff
import Theorems.hex_9f.hex_1f.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_log_numB
import Theorems.hex_70.hex_a7.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_numL_add_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DualMatrixMetricMeans
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.Proof.DualMatrixMetricMeans
theorem _root_.solution [IsTotallyComplex K] (hW : Df.WF) (S : IndefRows Df) (O : FunData K Df)
    (XM : InfinitePlace K → Matrix (Fin O.n) (Fin O.n) ℂ)
    (vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin O.n → K))
    (E : Type) [Field E] [NumberField E] (C x ε : ℝ) (hC : 0 ≤ C)
    (hl : LinTie O XM vm) (hx : 1 ≤ x) (hT : TestMap Df XM vm) (h : LeafIP S.toIndefData O C (numB x ε)) :
    MeanNormBound Df XM vm C O.f O.m O.N (numB x ε) (numL x ε) (O.Sig0 C (numB x ε)) ∧
      -((3 * C) * O.f * O.m * (O.N : ℝ) ^ 2 * numLa E x ε) ≤ meanInf K (lamMin hW S) := by
  rw [infinitePlaceBound_iff hW S O hl, log_numB] at h
  refine ⟨h.1 hT.2.ge, le_trans ?_ h.2⟩
  have h1 := numL_add_le E ε (by linarith : 0 < x)
  have h2 := Real.log_nonneg hx
  have h3 : 0 ≤ (3 * C * O.f * O.m * (O.N : ℝ) ^ 2) * (numLa E x ε - numL x ε) :=
    mul_nonneg (by positivity) (by linarith)
  linarith
end GlobalTheory.Proof.DualMatrixMetricMeans
