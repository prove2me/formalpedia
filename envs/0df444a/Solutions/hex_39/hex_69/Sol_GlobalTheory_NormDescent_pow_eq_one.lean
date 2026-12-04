-- Prove2me | solution 1 for GlobalTheory.NormDescent.pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:29:00.080483+00:00
-- url     : https://prove2.me/submissions/68a2fbd7-75eb-4d36-8d50-529d77b9d296

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_d5.hex_17.Thm_GlobalTheory_NormDescent_polar_comm
import Theorems.hex_80.hex_57.Thm_GlobalTheory_NormDescent_apply_zero
import Theorems.hex_ee.hex_9f.Thm_GlobalTheory_NormDescent_polar_nsmul
import Theorems.hex_f2.hex_dc.Thm_GlobalTheory_ToricData_polar_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormDescent
variable {X G : Type} [AddCommGroup X] [CommGroup G]
variable {q : X → G} (hB : ∀ a a' b, polar q (a + a') b = polar q a b * polar q a' b)
include hB
namespace GlobalTheory.NormDescent
theorem _root_.solution (hE : ∀ x, q (-x) = q x) {n : ℕ} (hK : ∀ a b, polar q (n • a) (n • b) = 1) (x : X) :
    q x ^ (2 * (n * n)) = 1 := by
  have e := hK x (-x)
  rw [polar_nsmul hB, polar_comm, polar_nsmul hB, polar, neg_add_cancel, apply_zero hB, hE, one_mul, ← mul_inv, ← sq,
    ← pow_mul, inv_pow, inv_eq_one, ← pow_mul] at e
  exact e
end GlobalTheory.NormDescent
