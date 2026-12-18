-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_TheoremB_DegAntisym_proof_a3145aad28ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:42:00.700503+00:00
-- url     : https://prove2.me/submissions/90dc306d-f215-4911-a535-bb89eb193b38

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_77.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PDegAntisym
import Theorems.hex_59.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lineClass_permWeight_a113fe72580c
import Theorems.hex_df.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPermute_d85890ec72da
import Theorems.hex_5c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Flag_blockSign_mul_self_a12250e20b18
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace DegAntisym
theorem _root_.solution : DegAntisym.Statement := by
  intro d w u
  have h : degAt d u = RestTerms.blockSign d.f d.N w * degAt d (permWeight d w u) := by
    simp only [degAt]
    rw [← intFl_blockPermute, map_pow (RestTerms.blockPermute d.f d.N w),
      blockPermute_lineClass_permWeight]
  rw [h, ← mul_assoc, RestTerms.Flag.blockSign_mul_self, one_mul]
end DegAntisym
end GroundTheory.Heights₂.Heights.TheoremB
