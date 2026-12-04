-- Prove2me | solution 1 for GlobalTheory.IntModelExists.exists_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:01:12.107849+00:00
-- url     : https://prove2.me/submissions/612dce98-0bcb-466f-a6af-eeca8b5ba5e5

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_12.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfUnifOfSubsingleton
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfUnit
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArcStatement
import Definitions.hex_e3.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantArcEigenbasisFlatBaseChangeStatement
import Definitions.hex_b4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPidStatement
import Definitions.hex_d5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChangeStatement
import Definitions.hex_d3.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitnessStatement
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcBasisBaseChange
import Theorems.hex_c7.hex_f0.Thm_GlobalTheory_IntModelExists_dualMap_id
import Theorems.hex_d5.hex_59.Thm_GlobalTheory_IntModelExists_maps_self
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_73.hex_52.Thm_GlobalTheory_ArcPull_nonempty_psiOn_top
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_54.hex_bb.Thm_GlobalTheory_NoTorus_pmaps_id
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_bd.hex_5c.Thm_GlobalTheory_UnifUniq_exists_isPullDeg_id
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_b1.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isoPullId_pgen
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.IntModelExists
open scoped CategoryTheory.Obj
namespace GlobalTheory.IntModelExists
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) (h : ∀ χ, PsiUnitOn D χ Set.univ) :
    ∃ p : Out.IsPullDeg (RingHom.id R) D D, (∀ q : D.P.A.left ⟶ D.P.A.left, q ≫ prj p = prj p ≫ q) ∧
      (∀ y, p.xe y = y) ∧ ∀ ν, LetBC p ν ν := by
  have : IsMonHom (Iso.refl D.P.A).hom := inferInstanceAs (IsMonHom (𝟙 D.P.A))
  have gp : IsGrpPullback D.P.A D.P.A (Out.specOf (RingHom.id R)) (Iso.refl D.P.A).hom.left :=
    (isGrpPullback_of_iso (Iso.refl D.P.A)).congr (specOf_id R).symm rfl
  obtain ⟨e, me, hF⟩ := grpPullback_iso gp (isGrpPullback_pullback D.P.A (Out.specOf (RingHom.id R)))
  have hF' : e.hom.left ≫ pullback.fst D.P.A.hom (Out.specOf (RingHom.id R)) = 𝟙 _ := hF
  obtain ⟨ψW⟩ := GlobalTheory.ArcPull.nonempty_psiOn_top D h
  obtain ⟨p, h₁, h₂, h₃⟩ := UnifUniq.exists_isPullDeg_id D D ⊤ trivial ψW e me
    (isoPullId (idIso D.P.L) hF') ((isGen_iff _).2 (isoPullId_pgen (idIso_isGen D.P.isLB) hF'))
    ((congrArg (_ ≫ ·) hF').trans (Category.comp_id _))
    (NoTorus.pmaps_id hF' (K := PUnit) (fun _ => eSec D.P.A) (fun _ => 1) D.rig_gen) (AddEquiv.refl _)
    (fun x => (congrArg (_ ≫ ·) hF').trans (Category.comp_id _))
    (fun x => NoTorus.pmaps_id hF' (K := PUnit) (fun _ => D.xK x) (fun _ => -1) (D.psi_gen x))
  subst h₁
  have hx : ∀ y, p.xe y = y := fun y => by rw [h₃]; rfl
  have hp : prj p = 𝟙 _ := hF'
  have hs : spMap (dualMap (RingHom.id R)) = 𝟙 _ := by
    rw [dualMap_id]; exact Spec.map_id (CommRingCat.of (DualNumber R))
  refine ⟨p, fun q => by rw [hp, Category.comp_id, Category.id_comp], hx, fun ν => ⟨?_, fun χ => ?_⟩⟩
  · exact ((congrArg (_ ≫ ·) hF').trans (Category.comp_id _)).trans
      ((congrArg (· ≫ ν.b.left) hs).trans (Category.id_comp _)).symm
  · exact maps_self hF' (eq_of_heq h₂) hs (Out.DegPre.gtφT D (epsR R) ν.b) _ ν.s ν.isGen (hx χ)
end GlobalTheory.IntModelExists
