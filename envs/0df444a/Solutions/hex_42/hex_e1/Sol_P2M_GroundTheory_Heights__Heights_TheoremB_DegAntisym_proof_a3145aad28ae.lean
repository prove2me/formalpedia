-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_DegAntisym_proof_a3145aad28ae
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:47.951969+00:00
-- url     : https://prove2.me/submissions/32ad3222-afb8-47d2-bd72-0843b4a8d6fc

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_77.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PDegAntisym
import Theorems.hex_5c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Flag_blockSign_mul_self_a12250e20b18
import Theorems.hex_59.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lineClass_permWeight_a113fe72580c
import Theorems.hex_df.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPermute_d85890ec72da
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
theorem solution : DegAntisym.Statement := by
  intro d w u
  have h : degAt d u = RestTerms.blockSign d.f d.N w * degAt d (permWeight d w u) := by
    simp only [degAt]
    rw [← intFl_blockPermute, map_pow (RestTerms.blockPermute d.f d.N w),
      blockPermute_lineClass_permWeight]
  rw [h, ← mul_assoc, RestTerms.Flag.blockSign_mul_self, one_mul]
