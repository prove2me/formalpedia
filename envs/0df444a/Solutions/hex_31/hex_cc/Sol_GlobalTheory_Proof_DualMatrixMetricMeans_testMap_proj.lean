-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.testMap_proj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:58:16.40075+00:00
-- url     : https://prove2.me/submissions/a84c9ba1-9f19-4b9d-85f1-e15ffda580be

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Theorems.hex_23.hex_ba.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_ker_dualMat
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
theorem solution (Df : DefSide Bs) :
    TestMap Df (fun _ => (1 : Matrix (Fin (Df.dQ Bs.μ0)) (Fin (Df.dQ Bs.μ0)) ℂ))
      (Matrix.toLin (Pi.basisFun K _) (Pi.basisFun K (Fin (Df.dQ Bs.μ0))).dualBasis (Df.Pq Bs.μ0)) := by
  refine ⟨fun _ => by simp, ?_⟩
  rw [← ker_dualMat, dualMat, LinearMap.toMatrix_toLin]
  rfl
