-- Prove2me | Definitions.hex_34.hex_12.Def_QEC_Import_Typed_c08eabc0d97f67cb
-- name    : QEC_Import_Typed_c08eabc0d97f67cb
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-20T21:16:56.370698+00:00
-- url     : https://prove2.me/theorems/34127702-7a31-4857-bd3b-a67354c6d0cb
-- title:
--   Exact source statement: BPTCommuting Projector Model: second Cut Pleft all scalar compression of region recoverable
-- statement:
--   The exact universally quantified proposition from Lean-QECert.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/ScalarCompression/LeftPhysical.lean#L30-L90

import Definitions.hex_80.hex_a9.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_LeftProbe
import Definitions.hex_8a.hex_17.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_LeftPhysical
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 12000000

noncomputable def QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_all_scalar_compression_of_region_recoverable_QECertTypedStatement : Prop :=
∀ {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa] (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (hcode : M.codeSpace.carrier ≠ ⊥)
    (hM : M.RegionErasureRecoverable region)
    (component : isotypicComponents
      (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region))
    {n : Nat} [NeZero n]
    (W : Submodule (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region)),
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
      ∀ X : Semantics.Operator (Semantics.CompositeSystem A W0),
        ∃ scalar : Complex, Pleft * X * Pleft = scalar • Pleft


