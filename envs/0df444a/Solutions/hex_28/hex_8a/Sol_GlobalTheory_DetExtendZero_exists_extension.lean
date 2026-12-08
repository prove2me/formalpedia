-- Prove2me | solution 1 for GlobalTheory.DetExtendZero.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:07:52.923483+00:00
-- url     : https://prove2.me/submissions/1971d8d2-5194-4787-b335-1372521a80d2

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Theorems.hex_2a.hex_c4.Thm_GlobalTheory_DetExtendZero_spMap_comp
import Theorems.hex_a2.hex_ab.Thm_GlobalTheory_DetExtendZero_dual_id
import Theorems.hex_be.hex_be.Thm_GlobalTheory_DetExtendZero_fst_toGen
import Theorems.hex_32.hex_da.Thm_GlobalTheory_DetExtendZero_exists_extValue
import Theorems.hex_51.hex_03.Thm_GlobalTheory_DetExtendZero_extValue_unique
import Theorems.hex_3d.hex_e4.Thm_GlobalTheory_DetExtendZero_IsExtValue_map
import Theorems.hex_93.hex_94.Thm_GlobalTheory_DetExtendZero_IsExtValue_change
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_98.hex_3c.Thm_GlobalTheory_ClosedPol_spMap_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_FamilyModel_spMap_comp
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_FrameCmp_spMap_comp
import Theorems.hex_b7.hex_4e.Thm_GlobalTheory_FramedBaseChange_dual_id
import Theorems.hex_c9.hex_ce.Thm_GlobalTheory_Frames_ChgBC_spMap_id
import Theorems.hex_1f.hex_99.Thm_GlobalTheory_GenericSpread_spMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_KS_KerZero_spMap_comp
import Theorems.hex_61.hex_1a.Thm_GlobalTheory_LevelTheta_spMap_comp
import Theorems.hex_79.hex_92.Thm_GlobalTheory_LevelTheta_spMap_id
import Theorems.hex_43.hex_80.Thm_GlobalTheory_PelTangent_spMap_comp
import Theorems.hex_58.hex_40.Thm_GlobalTheory_PolSpread_spMap_comp
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_RedPts_spMap_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_7a.hex_ce.Thm_GlobalTheory_SiegelFromSharp_spMap_id
import Theorems.hex_fe.hex_2f.Thm_GlobalTheory_Specialise_HasCoords_spMap_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_15.hex_8d.Thm_GlobalTheory_SplitReduction_spMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaCrit_spMap_comp
import Theorems.hex_07.hex_89.Thm_GlobalTheory_TopOfFamily_spMap_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_c1.hex_45.Thm_GlobalTheory_ZH_PowSec_spMap_id
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_ZH_TestMap_spMap_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_f5.hex_a2.Thm_GlobalTheory_ZM_FamOf_spMap_id
import Theorems.hex_f4.hex_6f.Thm_GlobalTheory_ZM_FamilyScheme_spMap_id
import Theorems.hex_d6.hex_b9.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_comp
import Theorems.hex_dd.hex_c2.Thm_GlobalTheory_ZM_GoodFibre_spMap_id
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_ZM_NearBuild_spMap_comp
import Theorems.hex_7f.hex_e8.Thm_GlobalTheory_ZM_UnivProp_spMap_comp
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
open GlobalTheory GlobalTheory.DetExtendZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {U : (Xo.XF c).Opens} {τ : E →+* ℂ}
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
namespace GlobalTheory.DetExtendZero
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)) (U : (Xo.XF c).Opens) (τ : E →+* ℂ), EigStable Y.t c → IsOpen (FramedFlatCoordinates.compactification Y U) → ∀ sig ∈ FramedFlatCoordinates.sections Y U τ, ∃ f : RamifiedPlacesSplitEigen.Rule Y, RamifiedPlacesSplitEigen.IsDetSection Y τ f ∧ ∀ (R : Type) [CommRing R] (j : c.F →+* R) (a : FramedFlatCoordinates.Framed Y U τ R j), f R j (a.x ≫ pullback.fst _ _) a.v a.w = sig R j a := by
  intro E _ _ _ H Dw l Xo c Y U τ hT hU sig hs
  let f : RamifiedPlacesSplitEigen.Rule Y := fun R _ φ x v w => @Classical.epsilon R ⟨0⟩ (IsExtValue sig φ x v w)
  have hf : ∀ (R : Type) [CommRing R] (φ : c.F →+* R) (x : Sp R ⟶ Y.X) v w, RamifiedPlacesSplitEigen.IsFrame Y τ φ x v w →
      IsExtValue sig φ x v w (f R φ x v w) := fun R _ φ x v w h =>
    Classical.epsilon_spec_aux ⟨0⟩ _ (exists_extValue hT hU hs h)
  refine ⟨f, ⟨fun R _ φ x v v' w w' M N h h' hM hN => ?_, fun R R' _ _ g φ x v w v' w' h h' hv hw => ?_⟩,
    fun R _ j a => ?_⟩
  · exact IsExtValue.change hT hU hs h h' hM hN (hf _ _ _ _ _ h) (hf _ _ _ _ _ h')
  · exact extValue_unique hT hU h' (hf _ _ _ _ _ h') ((hf _ _ _ _ _ h).map g hv hw)
  · have h : RamifiedPlacesSplitEigen.IsFrame Y τ j (a.x ≫ pullback.fst _ _) a.v a.w := by
      refine ⟨?_, a.v_basis, a.w_basis⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc, a.x_over, spMap_comp]
    refine (hf _ _ _ _ _ h).1 R (RingHom.id R) j a ⟨rfl, ?_, fun i => ?_, fun i => ?_⟩
    · rw [spMap_id R, Category.id_comp, Category.assoc, fst_toGen, Category.comp_id]
    · rw [dual_id]; exact (Category.id_comp _).symm
    · rw [dual_id]; exact (Category.id_comp _).symm
end GlobalTheory.DetExtendZero
