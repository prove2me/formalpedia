-- Prove2me | solution 1 for GlobalTheory.RingChain.RingDesc.base_fp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:11.826745+00:00
-- url     : https://prove2.me/submissions/13c36b0f-6e78-4245-be4f-5d7496ad63a5

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExt
import Definitions.hex_e1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComapFiniteProjectiveSpan
import Definitions.hex_1b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationDescends
import Definitions.hex_f0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationBaseChange
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Definitions.hex_0e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeIff
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Definitions.hex_b6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_af.hex_65.Thm_GlobalTheory_PolFan_IsPolFanOn_of_equiv
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_de.hex_77.Thm_GlobalTheory_RingChain_FrobLin_Univ_ext
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.RingDesc
namespace GlobalTheory.RingChain.RingDesc
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] {π : A} (hπ : π ≠ 0) (h : ℕ) :
    Module.Finite A (baseOf π h) ∧ Module.Projective A (baseOf π h) := by
  have e : (Fin h → A) ≃ₗ[A] baseOf π h :=
    (LinearEquiv.ofInjective (LinearMap.lsmul A (Fin h → A) π) (smul_right_injective _ hπ)).trans
      (LinearEquiv.ofEq _ _ (by
        ext x
        rw [Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨fun ⟨y, e⟩ => ⟨y, trivial, e⟩, fun ⟨y, _, e⟩ => ⟨y, e⟩⟩))
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
end GlobalTheory.RingChain.RingDesc
