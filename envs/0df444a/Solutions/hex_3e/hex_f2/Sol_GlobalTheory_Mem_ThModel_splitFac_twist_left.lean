-- Prove2me | solution 1 for GlobalTheory.Mem.ThModel.splitFac_twist_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:00:57.013164+00:00
-- url     : https://prove2.me/submissions/8a40c839-99a4-4f9d-a39b-6308591a9783

import Mathlib
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankOrth
import Definitions.hex_60.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSignatureDecompositionDiagonal
import Definitions.hex_da.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrameBasisMatrixOrthogonalProperties
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_68.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitFacTwistRight
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ThModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Mem.ThModel
theorem _root_.solution {V W : HSp D} (h : V.rank ≠ W.rank) (χ χ' ν : IdC D) (x y : (AE D)ˣ) :
    splitFac V W (χ * ν) χ' x y = (if V.rank < W.rank then ν y else (ν y)⁻¹) * splitFac V W χ χ' x y := by
  unfold splitFac
  by_cases k : V.rank < W.rank
  · rw [if_pos k.le, if_pos k.le, if_pos k, MonoidHom.mul_apply, mul_comm (χ y), mul_left_comm]
  · have k' : ¬ V.rank ≤ W.rank := by omega
    rw [if_neg k', if_neg k', if_neg k, MonoidHom.mul_apply, _root_.mul_inv_rev, mul_left_comm]
end GlobalTheory.Mem.ThModel
