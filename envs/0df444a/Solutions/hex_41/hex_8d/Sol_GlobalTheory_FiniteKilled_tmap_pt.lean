-- Prove2me | solution 1 for GlobalTheory.FiniteKilled.tmap_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:37.076264+00:00
-- url     : https://prove2.me/submissions/76919215-fe77-4c32-920e-20be44747ae0

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteKilled
variable {S' : Scheme.{0}} {A B : CommRingCat.{0}} (jU : Spec A ⟶ S') {Z : Over S'}
  (jW : Spec B ⟶ Z.left) (φ : A ⟶ B)
variable {jU jW φ}
namespace GlobalTheory.FiniteKilled
theorem _root_.solution (hc : Spec.map φ ≫ jU = jW ≫ Z.hom) {R R' : CommRingCat.{0}} {χ : A ⟶ R}
    {χ' : A ⟶ R'} (σ : R ⟶ R') (h : χ ≫ σ = χ') (ψ : B ⟶ R) (h' : φ ≫ ψ = χ) :
    tmap jU σ h ≫ pt hc ψ h' = pt hc (ψ ≫ σ) (by rw [← Category.assoc, h', h]) := by
  ext1
  change Spec.map σ ≫ Spec.map ψ ≫ jW = Spec.map (ψ ≫ σ) ≫ jW
  rw [Spec.map_comp, Category.assoc]
end GlobalTheory.FiniteKilled
