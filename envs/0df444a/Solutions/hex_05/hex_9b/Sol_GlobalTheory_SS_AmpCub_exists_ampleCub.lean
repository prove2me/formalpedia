-- Prove2me | solution 1 for GlobalTheory.SS.AmpCub.exists_ampleCub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:50:19.693482+00:00
-- url     : https://prove2.me/submissions/b23a191a-21c1-495b-8ced-f1b5b769c623

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_cd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVarietyStatement
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSabExtension
import Definitions.hex_f2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNonzeroLocusEqOfIsAffineOpen
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAmpleCubSpFibre
import Theorems.hex_a1.hex_8a.Thm_GlobalTheory_SS_AmpCub_cube_symm
import Theorems.hex_ee.hex_3a.Thm_GlobalTheory_SS_AmpCub_nonempty_preimage
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_43.hex_57.Thm_GlobalTheory_TripleExt_cls_cube
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.AmpCub
open GlobalTheory.CechPic GlobalTheory.TripleExt GlobalTheory.EndOnTorsion GlobalTheory.AmpleStabFinite GlobalTheory.AbLaw
variable {k : Type} [Field k] {H : Over (Sp k)} [GrpObj H] [IsCommMonObj H]
namespace GlobalTheory.SS.AmpCub
theorem _root_.solution [IsAlgClosed k] [LocallyOfFiniteType H.hom] [IsIntegral H.left] [H.left.IsSeparated]
    {c : CechPic.Pic H.left} (hc : cubeCls (x3 H) c = 0) {W : H.left.Opens} (hW : IsLocus c W)
    (ha : IsAffineOpen W) (hne : (W : Set H.left).Nonempty) : ∃ L : LB H.left, AmpleCub H L := by
  have isoι : IsIso (ι[H]).left := inferInstanceAs (IsIso ((Over.forget _).map ι[H]))
  have hW' : IsLocus (CechPic.pull (ι[H]).left c) ((ι[H]).left ⁻¹ᵁ W) := by
    obtain ⟨M, hM, s, rfl, rfl⟩ := hW
    exact ⟨_, pull_isLB hM _, secPull s _, rfl, nonzeroLocus_secPull _ _⟩
  obtain ⟨L, hL, e⟩ := cls_surj (c + CechPic.pull (ι[H]).left c)
  have hc' := cube_symm hc
  have hW'' := hW.add hW'
  rw [← e] at hc' hW''
  refine ⟨L, hL, (cls_eq_zero_iff (isLB_cube _ hL)).1 ((cls_cube _ hL).trans hc'),
    (cls_eq_zero_iff (LB.isLB_linComb hL _ _)).1 ?_, 2, one_le_two,
    ample hL hc' hW'' (ha.inf (ha.preimage _)) (nonempty_preirreducible_inter W.isOpen
      (TopologicalSpace.Opens.isOpen _) hne (nonempty_preimage _ hne))⟩
  rw [cls_linComb hL, Fin.sum_univ_two]
  show (1 : ℤ) • CechPic.pull (ι[H]).left (cls L hL) + (-1 : ℤ) • CechPic.pull (𝟙 H.left) (cls L hL) = 0
  rw [pull_id, e, map_add, ← pull_comp, ← Over.comp_left, GrpObj.inv_comp_inv, Over.id_left, pull_id]
  abel
end GlobalTheory.SS.AmpCub
