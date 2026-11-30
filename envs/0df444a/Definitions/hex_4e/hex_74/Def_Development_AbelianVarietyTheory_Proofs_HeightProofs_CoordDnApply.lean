-- Prove2me | Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:05:59.67777+00:00
-- url     : https://prove2.me/theorems/4e74168a-6417-4ea8-bd73-d8665fbcfdcc
-- title:
--   Coord Dn Apply
-- statement:
--   Definitions and structural lemmas for Coord Dn Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CoordDnApply.lean

import Mathlib
import Definitions.hex_5c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_StdCharIffInt
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
namespace GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Gen
variable {R : Type} [CommRing R] {a b : ℕ}
def thenTr (φ : Matrix (Fin a) (Fin b) R ≃ₗ[R] Matrix (Fin a) (Fin b) R) :
    Matrix (Fin a) (Fin b) R ≃ₗ[R] Matrix (Fin b) (Fin a) R :=
  φ.trans (Matrix.transposeLinearEquiv _ _ R R)
end Gen
open GlobalTheory.IndefiniteRowSideFullHecke
instance topRing (D : D7) : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) _
theorem gramInv_mul (A : HSp D) : HeisenbergWeilMatrices.gramInvA A * HeisenbergWeilMatrices.gramA A = 1 := by
  unfold HeisenbergWeilMatrices.gramInvA HeisenbergWeilMatrices.gramA
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (gram_det_ne A))]
  exact Matrix.map_one _ (incA D).map_zero (incA D).map_one
def coordUp (A B : HSp D) : HeisenbergWeilMatrices.WA A B ≃ₗ[AE D] WA A B :=
  leftMul (HeisenbergWeilMatrices.gramA A) (HeisenbergWeilMatrices.gramInvA A) (gramInv_mul A)
def coordDn (V W : HSp D) : HeisenbergWeilMatrices.WA W V ≃ₗ[AE D] WA V W :=
  thenTr (coordUp W V)
structure IsCoord {V W A B : HSp D} (φ : HeisenbergWeilMatrices.WA A B ≃ₗ[AE D] WA V W) : Prop where
  cont : Continuous φ
  cont_symm : Continuous φ.symm
  herm : ∀ x y, hHom V W (φ y) (φ x) = HeisenbergWeilMatrices.herm x y
  rat : ∀ x, φ x ∈ ratL V W ↔ x ∈ HeisenbergWeilMatrices.WQ A B
  inf : ∀ x, (φ x).map (infPart D) = 0 ↔ x.map (infPart D) = 0
  fin : ∀ x, (φ x).map (finPart D) = 0 ↔ x.map (finPart D) = 0
end GlobalTheory.DualPairCompare
end


