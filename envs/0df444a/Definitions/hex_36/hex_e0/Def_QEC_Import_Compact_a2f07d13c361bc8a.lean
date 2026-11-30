-- Prove2me | Definitions.hex_36.hex_e0.Def_QEC_Import_Compact_a2f07d13c361bc8a
-- name    : QEC_Import_Compact_a2f07d13c361bc8a
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-19T09:50:07.125154+00:00
-- url     : https://prove2.me/theorems/36e0c896-d487-4ebc-bade-9e621ba2fa46
-- title:
--   Exact source statement: BPTCommuting Projector Model: second Cut compressed Code is Symmetric Projection
-- statement:
--   The exact universally quantified proposition of the linked Lean-QECert source lemma.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/SecondCut/ProjectionBlock.lean#L121-L145

import Definitions.hex_58.hex_20.Def_QEC_Bounds_BPTDisentangling_SecondCut_LeftPhysical
import Definitions.hex_b4.hex_e4.Def_QEC_Bounds_BPTDisentangling_SecondCut_ProjectionBlock
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
noncomputable def QEC.Bounds.BPTCommutingProjectorModel.secondCut_compressedCode_isSymmetricProjection_QECertStatement : Prop :=
∀ {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa] (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (component : isotypicComponents
      (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region)),
let A := M.fourFactorA region
    let H := component.1.restrictScalars Complex
    let CD := Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region)
    let J := tensorTripleSubtypeEmbedding (A := A) (C := CD) H
    ((LinearMap.adjoint J).comp ((M.secondCutCodeLift region).comp J)).IsSymmetricProjection


