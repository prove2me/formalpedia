-- Prove2me | solution 1 for GlobalTheory.PDivGroup.free_finite_omega_ext_of_isDiscreteValuationRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:01:39.677234+00:00
-- url     : https://prove2.me/submissions/5bf96dcc-b553-4a45-bcb9-db0160cdf646

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFinite
import Theorems.hex_15.hex_d8.Thm_GlobalTheory_PDivGroup_finrank_generic_le_special_and_free
import Theorems.hex_ea.hex_a1.Thm_GlobalTheory_PDivGroup_finite_omega_of_natCast_eq_zero
import Theorems.hex_08.hex_11.Thm_GlobalTheory_PDivGroup_finrank_fibre_omega_add
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_b2.hex_38.Thm_GlobalTheory_PDivGroup_exact_rigOfOmega_rigToExt
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_PDivGroup_primLie_bijective
import Theorems.hex_04.hex_0e.Thm_GlobalTheory_PDivGroup_rigOfOmega_injective_of_eq_zero
import Theorems.hex_c9.hex_13.Thm_GlobalTheory_PDivGroup_rigToExt_surjective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup
variable {p : ℕ} {R : Type} [CommRing R]
variable [Fact p.Prime]
namespace GlobalTheory.PDivGroup
theorem _root_.solution
    (hW : GlobalTheory.Published.BarsottiTateDieudonne.WittModule) (p : ℕ) [Fact p.Prime] (R : Type)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (h : (p : R) = 0) (G : PDivGroup p R) :
    Module.Free R G.omega ∧ Module.Finite R G.omega ∧ Module.Free R G.dual.omega ∧
      Module.Finite R G.dual.omega ∧ Module.Free R G.VecExt ∧ Module.Finite R G.VecExt ∧
      Module.Free R G.RigExt ∧ Module.Finite R G.RigExt := by
  haveI f1 := G.finite_omega_of_natCast_eq_zero h
  haveI f2 := G.dual.finite_omega_of_natCast_eq_zero h
  have k1 := G.finrank_fibre_omega_add hW h (FractionRing R)
  have k2 := G.finrank_fibre_omega_add hW h (IsLocalRing.ResidueField R)
  obtain ⟨a1, a2⟩ := finrank_generic_le_special_and_free (R := R) (M := G.omega)
  obtain ⟨b1, b2⟩ := finrank_generic_le_special_and_free (R := R) (M := G.dual.omega)
  haveI g1 : Module.Free R G.omega := a2 (by omega)
  haveI g2 : Module.Free R G.dual.omega := b2 (by omega)
  let e : G.VecExt ≃ₗ[R] Module.Dual R G.dual.omega :=
    (G.extCharEquiv h).trans (LinearEquiv.ofBijective _ (G.primLie_bijective h))
  haveI g3 : Module.Free R G.VecExt := .of_equiv e.symm
  haveI f3 : Module.Finite R G.VecExt := .equiv e.symm
  obtain ⟨s, hs⟩ := G.rigToExt.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 G.rigToExt_surjective)
  let e' : G.RigExt ≃ₗ[R] G.omega × G.VecExt :=
    (G.exact_rigOfOmega_rigToExt.splitSurjectiveEquiv (G.rigOfOmega_injective_of_eq_zero h)
      ⟨s, hs⟩).1
  exact ⟨g1, f1, g2, f2, g3, f3, .of_equiv e'.symm, .equiv e'.symm⟩
end GlobalTheory.PDivGroup
