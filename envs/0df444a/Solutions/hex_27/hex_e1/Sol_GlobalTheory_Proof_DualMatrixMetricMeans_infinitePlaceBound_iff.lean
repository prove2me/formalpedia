-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.infinitePlaceBound_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:34.583703+00:00
-- url     : https://prove2.me/submissions/613a94b1-85ac-457d-b3cb-8e628917ff94

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Theorems.hex_23.hex_ba.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_ker_dualMat
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_htMap_quot
import Theorems.hex_78.hex_62.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_exists_induced_iff
import Theorems.hex_0c.hex_38.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_exists_lower_iff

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
    {XM : InfinitePlace K → Matrix (Fin O.n) (Fin O.n) ℂ}
    {vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin O.n → K)} (h : LinTie O XM vm) (C b : ℝ) :
    LeafIP S.toIndefData O C b ↔
      (Df.U Bs.μ0 ≤ LinearMap.ker vm → MeanNormBound Df XM vm C O.f O.m O.N b (Real.log b) (O.Sig0 C b)) ∧
        -(3 * C * O.f * O.m * (O.N : ℝ) ^ 2 * Real.log b) ≤ meanInf K (lamMin hW S) := by
  unfold LeafIP
  refine and_congr ?_ (exists_lower_iff hW S _)
  rw [h.2, ← ker_dualMat, ← exists_induced_iff hW]
  unfold MeanNormBound FunData.bIPa
  constructor
  · rintro H ⟨vb, hvb⟩
    rw [← htMap_quot hW h.1 vm vb hvb]
    exact H vb hvb
  · intro H vb hvb
    rw [htMap_quot hW h.1 vm vb hvb]
    exact H ⟨vb, hvb⟩
end GlobalTheory.Proof.DualMatrixMetricMeans
