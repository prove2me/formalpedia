-- Prove2me | Definitions.hex_ed.hex_81.Def_QEC_Import_Typed_a360fd0a9c529c33
-- name    : QEC_Import_Typed_a360fd0a9c529c33
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-20T20:35:20.487843+00:00
-- url     : https://prove2.me/theorems/ed813117-55e1-477e-9199-7bf6609117c2
-- title:
--   Exact source statement: BPTCommuting Projector Model: second Cut Pleft compressed scalar for left probe
-- statement:
--   The exact universally quantified proposition from Lean-QECert.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/ScalarCompression/LeftProbe.lean#L28-L65

import Definitions.hex_9d.hex_fb.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_Coordinates
import Definitions.hex_80.hex_a9.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_LeftProbe
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 300000

noncomputable def QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_compressed_scalar_for_left_probe_QECertTypedStatement : Prop :=
∀ {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa] (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (hM : M.RegionErasureRecoverable region)
    (H W0 : Submodule Complex (M.fourFactorB region))
    {n : Nat} [NeZero n]
    (J : Semantics.CompositeSystem
        (Semantics.CompositeSystem (M.fourFactorA region) H)
        (Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region)) →ₗ[Complex]
      Semantics.CompositeSystem
        (Semantics.CompositeSystem (M.fourFactorA region) (M.fourFactorB region))
        (Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region)))
    (hJ : J = tensorTripleSubtypeEmbedding (A := M.fourFactorA region)
      (C := Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region)) H)
    (Rcompressed : Semantics.Operator
      (Semantics.CompositeSystem
        (Semantics.CompositeSystem (M.fourFactorA region) H)
        (Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region))))
    (hreconstruct : M.secondCutCodeLift region =
      J.comp (Rcompressed.comp (LinearMap.adjoint J)))
    (U : Semantics.UnitaryTransport H
      (Semantics.CompositeSystem W0 (isotypicLiftedMultiplicity.{0} n)))
    (X : Semantics.Operator (Semantics.CompositeSystem (M.fourFactorA region) W0)),
∃ scalar : Complex,
      Rcompressed *
          overlapLiftLeft
            (C := Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region))
            ((unitaryLTensor (M.fourFactorA region) U).symm.conjOperator
              (rightTensorExtensionAfterLeft (M.fourFactorA region) W0
                (isotypicLiftedMultiplicity.{0} n) X)) *
          Rcompressed =
        scalar • Rcompressed


