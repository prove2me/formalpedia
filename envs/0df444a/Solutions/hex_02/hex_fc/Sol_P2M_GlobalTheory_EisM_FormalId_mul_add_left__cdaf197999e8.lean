-- Prove2me | solution 1 for P2M_GlobalTheory_EisM_FormalId_mul_add_left__cdaf197999e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:06:55.543659+00:00
-- url     : https://prove2.me/submissions/869f7d61-8253-4522-b3b9-7cf56c63d8f8

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentities
import Theorems.hex_51.hex_9a.Thm_P2M_GlobalTheory_EisM_FormalId_mul_comm__283075bda407
import Theorems.hex_8e.hex_a9.Thm_P2M_GlobalTheory_EisM_FormalId_mul_add_right__35c3a8faaea4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.FormalId
variable {R : Type} [CommRing R]
namespace GlobalTheory.EisM.FormalId
theorem _root_.solution (a a' b : ℕ → R) : mul (a + a') b = mul a b + mul a' b := by
  rw [mul_comm', mul_add_right', mul_comm' b, mul_comm' b]
end GlobalTheory.EisM.FormalId
