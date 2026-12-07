-- Prove2me | solution 1 for GlobalTheory.SlopeEigen.isVB_of_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:25:31.374783+00:00
-- url     : https://prove2.me/submissions/6e5aad88-cd98-4510-aa07-86dc082a33e0

import Mathlib
import Definitions.hex_c6.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrobeniusTwistEigen
import Definitions.hex_71.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfScaledAlongPerm
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_14.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPoints
import Definitions.hex_1a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeAndEigenDegrees
import Theorems.hex_b5.hex_a5.Thm_GlobalTheory_VB_IsVB_isTorsionFree
import Theorems.hex_5b.hex_80.Thm_P2M_GlobalTheory_VB_isVB_of_isTorsionFree_and_isSubbundle_sat__55a2c806041e
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistEigen
open GlobalTheory.QCoh (IsFiniteQC stalkLinear)
open GlobalTheory GlobalTheory.SlopeEigen
variable {k : Type} [Field k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
namespace GlobalTheory.SlopeEigen
theorem _root_.solution (hC : IsSmoothProjCurve k C) {E G : C.Modules} {r : ℕ} (hE : IsVB E r)
    (i : G ⟶ E) [Mono i] [IsFiniteQC G] : IsVB G (genRank G) :=
  (isVB_of_isTorsionFree_and_isSubbundle_satι k C hC).1 G (hE.isTorsionFree.of_mono i)
end GlobalTheory.SlopeEigen
