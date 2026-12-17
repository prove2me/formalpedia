-- Prove2me | solution 1 for GlobalTheory.FlagGen.isFrame_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:11.083436+00:00
-- url     : https://prove2.me/submissions/71cc4a4e-95af-4777-b937-c831ead204fe

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_06.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenAction
import Definitions.hex_07.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetUniEqOne
import Theorems.hex_e6.hex_d7.Thm_GlobalTheory_FlagGen_det_uni_eq_one
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_47.hex_5d.Thm_GlobalTheory_FlagEmb_eig_of_comb
import Theorems.hex_b3.hex_11.Thm_GlobalTheory_FlagEmb_existsUnique_comb_change
import Theorems.hex_d8.hex_6b.Thm_GlobalTheory_FlagEmb_exists_comb
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_GermJets_exists_comb
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_RigidGeneric_exists_comb
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_SaturatedSections_exists_comb
import Theorems.hex_84.hex_33.Thm_GlobalTheory_SecLimit_exists_comb
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_SegreCoord_exists_comb
import Theorems.hex_06.hex_82.Thm_GlobalTheory_TermSize_exists_comb
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_ThetaToObj_exists_comb
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_2b.hex_af.Thm_GlobalTheory_UU_ExpTotal_exists_comb
import Theorems.hex_19.hex_be.Thm_GlobalTheory_UU_SchurComp_exists_comb
import Theorems.hex_df.hex_e9.Thm_GlobalTheory_ZH_AbPol_exists_comb
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_ZH_AdaptedSpan_exists_comb
import Theorems.hex_02.hex_05.Thm_GlobalTheory_ZH_LinkMatrix_exists_comb
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.FlagGen
open GlobalTheory GlobalTheory.FlagGen
namespace GlobalTheory.FlagGen
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
    {c : Coeff l} {X : Scheme.{0}} (t : SAB H X) {R : Type} [CommRing R] (g : c.F →+* R) (x0 : Sp R ⟶ X)
    (u : Vecs Dw t R), GlobalTheory.LocM.IsFrame t g x0 u → ∀ s : ∀ τ, Low (Dw.mult τ) → R, ∃ v : Vecs Dw t R,
      GlobalTheory.LocM.IsFrame t g x0 v ∧ ∀ τ i, IsCombAtG t x0 (u τ) (fun j => uni (s τ) j i) (v τ i) := by
  intro E _ _ _ H Dw l c X t R _ g x0 u hu s
  choose v hvt hvc using fun τ (i : Fin (Dw.mult τ)) =>
    GlobalTheory.FlagEmb.exists_comb t (fun j => (hu.1 τ j).1) (fun j => uni (s τ) j i)
  refine ⟨v, ⟨fun τ i => ⟨hvt τ i, fun a => ?_⟩, fun τ w hw hE => ?_⟩, hvc⟩
  · exact GlobalTheory.FlagEmb.eig_of_comb t _ _ _ a _ (fun j => ⟨(hu.1 τ j).1, (hu.1 τ j).2 a⟩) (hvc τ i)
  · exact GlobalTheory.FlagEmb.existsUnique_comb_change t (fun j => (hu.1 τ j).1) (Matrix.of (uni (s τ)))
      (by rw [det_uni_eq_one]; exact isUnit_one) (hvc τ) hw (hu.2 τ w hw hE)
end GlobalTheory.FlagGen
