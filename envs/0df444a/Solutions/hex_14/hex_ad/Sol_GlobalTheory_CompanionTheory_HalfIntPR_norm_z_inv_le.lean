-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.norm_z_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:11:16.171637+00:00
-- url     : https://prove2.me/submissions/e29b66df-8d37-4707-b442-08c7fcbb6426

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_7d.hex_9d.Thm_GlobalTheory_CompanionTheory_HalfIntPR_im_le_norm
import Theorems.hex_53.hex_02.Thm_GlobalTheory_CompanionTheory_HalfIntPR_one_le_Ht
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I
namespace GlobalTheory.CompanionTheory.HalfIntPR
theorem _root_.solution (z : ℍ) : ‖(z : ℂ)‖⁻¹ ≤ Ht z :=
  (inv_anti₀ z.im_pos (im_le_norm z)).trans (one_le_Ht z).2.1
end GlobalTheory.CompanionTheory.HalfIntPR
