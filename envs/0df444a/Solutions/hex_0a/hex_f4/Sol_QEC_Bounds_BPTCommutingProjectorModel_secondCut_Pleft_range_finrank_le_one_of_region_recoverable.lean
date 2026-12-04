-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_range_finrank_le_one_of_region_recoverable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T18:33:12.254661+00:00
-- url     : https://prove2.me/submissions/32089796-f886-4bb8-8397-14f143eb3105

import Definitions.hex_8a.hex_17.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_LeftPhysical
import Definitions.hex_3f.hex_5f.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_RankOne
import Definitions.hex_36.hex_9a.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_LeftRankOne
import Theorems.hex_41.hex_dd.Thm_QEC_Bounds_BPTCommutingProjectorModel_secondCut_Pleft_range_finrank_le_one_of_region_recoverable_QECertTyped
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 1600000
theorem solution
    (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (hcode : M.codeSpace.carrier ≠ ⊥)
    (hM : M.RegionErasureRecoverable region)
    (component : isotypicComponents
      (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region))
    {n : Nat} [NeZero n]
    (W : Submodule (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region)) :
    let A := M.fourFactorA region
    let H := component.1.restrictScalars Complex
    let W0 := W.restrictScalars Complex
    let N := isotypicLiftedMultiplicity.{0} n
    let CD := Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region)
    ∀ (U : Semantics.UnitaryTransport H (Semantics.CompositeSystem W0 N))
      (Pleft : Semantics.Operator (Semantics.CompositeSystem A W0))
      (Qright : Semantics.Operator (Semantics.CompositeSystem N CD)),
      M.secondCutCodeLift region * M.secondCutSectorLift region component =
          M.secondCutCodeLift region →
      (unitaryLTensor A U).conjOperator
          (overlapProjectorOnIsotypicComponent
            (M.fourFactorProjectorABLocal region) component) =
          rightTensorExtensionAfterLeft A W0 N Pleft →
      (unitaryRTensor U CD).conjOperator
          (overlapRightProjectorOnIsotypicComponent
            (M.fourFactorProjectorABLocal region) (M.secondCutProjectorBbarM region) component) =
          leftTensorExtensionBeforeRight W0 N CD Qright →
      Module.finrank Complex (LinearMap.range Pleft) ≤ 1 := by
  first
    | (apply QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_range_finrank_le_one_of_region_recoverable_QECertTyped; done)
    | (apply QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_range_finrank_le_one_of_region_recoverable_QECertTyped; all_goals (first | assumption | rfl | simp only []))
