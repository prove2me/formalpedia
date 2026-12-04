-- Prove2me | Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceInverseGramConjSmulEq
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceInverseGramConjSmulEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T14:21:49.891854+00:00
-- url     : https://prove2.me/theorems/d2d932a5-12f7-58ee-90d7-187409ba136f
-- title:
--   Trace Inverse Gram Conj Smul Eq
-- statement:
--   Definitions and structural lemmas for Trace Inverse Gram Conj Smul Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceInverseGramConjSmulEq.lean

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan
variable {D : D7}
theorem frameMatrix_mul_frameMatrixInv (S : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) : frP S b * frPinv S b = 1 :=
  Module.Basis.toMatrix_mul_toMatrix_flip _ _
theorem frPinv_mul_frP (S : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) : frPinv S b * frP S b = 1 :=
  Module.Basis.toMatrix_mul_toMatrix_flip _ _
theorem isoPair_re (S : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) :
    GlobalTheory.VolTransport.IsoPair (D.sp.cm.sig : D.host.E →+* D.host.E) (reS S b).gram S.gram (frP S b) (frPinv S b) := by
  refine ⟨frameMatrix_mul_frameMatrixInv S b, frPinv_mul_frP S b, ?_, ?_⟩
  · have := GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.embMat_isom D.sp.cm (reS S b) S LinearMap.id (fun x y => rfl)
    have e : (LinearMap.toMatrix (reS S b).frame S.frame) LinearMap.id = frP S b :=
      LinearMap.toMatrix_id_eq_basis_toMatrix b S.frame
    rw [← e]; exact this
  · have := GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.embMat_isom D.sp.cm S (reS S b) LinearMap.id (fun x y => rfl)
    have e : (LinearMap.toMatrix S.frame (reS S b).frame) LinearMap.id = frPinv S b :=
      LinearMap.toMatrix_id_eq_basis_toMatrix S.frame b
    rw [← e]; exact this
def reGrp (S : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) : GA D (reS S b) ≃* GA D S :=
  GlobalTheory.VolTransport.conjA (isoPair_re S b)
theorem reW_continuous (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) : Continuous (reW S T b) := by
  haveI : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
  unfold reW
  exact continuous_id.matrix_mul continuous_const
set_option synthInstance.maxHeartbeats 200000 in
theorem mul_mul_cancel {m n : ℕ} (x : Matrix (Fin m) (Fin n) (AE D)) (A B : Matrix (Fin n) (Fin n) (AE D))
    (h : A * B = 1) : x * A * B = x := by
  rw [Matrix.mul_assoc, h, Matrix.mul_one]
variable (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V)
def reWinv (x : WO S T) : WO (reS S b) T :=
  HMul.hMul (α := Matrix (Fin T.rank) (Fin S.rank) (AE D)) x ((frP S b).map (incA D))
theorem frPinv_frP_A : HMul.hMul (α := Matrix (Fin S.rank) (Fin S.rank) (AE D)) ((frPinv S b).map (incA D))
    ((frP S b).map (incA D)) = 1 := by
  rw [← Matrix.map_mul, frPinv_mul_frP, Matrix.map_one _ (map_zero _) (map_one _)]
theorem map_frameMatrix_mul_map_frameMatrixInv : HMul.hMul (α := Matrix (Fin S.rank) (Fin S.rank) (AE D)) ((frP S b).map (incA D))
    ((frPinv S b).map (incA D)) = 1 := by
  rw [← Matrix.map_mul, frameMatrix_mul_frameMatrixInv, Matrix.map_one _ (map_zero _) (map_one _)]
theorem reW_reWinv (x : WO S T) : reW S T b (reWinv S T b x) = x :=
  mul_mul_cancel x _ _ (map_frameMatrix_mul_map_frameMatrixInv S b)
theorem reWinv_reW (x : WO (reS S b) T) : reWinv S T b (reW S T b x) = x :=
  mul_mul_cancel x _ _ (frPinv_frP_A S b)
theorem reW_add (x y : WO (reS S b) T) : reW S T b (x + y) = reW S T b x + reW S T b y :=
  Matrix.add_mul (x : Matrix (Fin T.rank) (Fin S.rank) (AE D)) y _
theorem reW_zero : reW S T b 0 = 0 :=
  Matrix.zero_mul (α := AE D) (l := Fin T.rank) ((frPinv S b).map (incA D))
theorem reWinv_continuous : Continuous (reWinv S T b) := by
  haveI : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
  unfold reWinv
  exact continuous_id.matrix_mul continuous_const
def reWAdd : WO (reS S b) T →+ WO S T where
  toFun := reW S T b
  map_zero' := reW_zero S T b
  map_add' := reW_add S T b
def reWHomeo : WO (reS S b) T ≃ₜ WO S T where
  toFun := reW S T b
  invFun := reWinv S T b
  left_inv := reWinv_reW S T b
  right_inv := reW_reWinv S T b
  continuous_toFun := reW_continuous S T b
  continuous_invFun := reWinv_continuous S T b
def reFEquiv : (WO S T → ℂ) ≃ₗ[ℂ] (WO (reS S b) T → ℂ) :=
  { reF S T b with
    invFun := fun f x => f (reWinv S T b x)
    left_inv := fun f => funext fun x => by
      show f (reW S T b (reWinv S T b x)) = f x
      rw [reW_reWinv]
    right_inv := fun f => funext fun x => by
      show f (reWinv S T b (reW S T b x)) = f x
      rw [reWinv_reW] }
end GlobalTheory.AdSpan


