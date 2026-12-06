-- Prove2me | solution 2 for GlobalTheory.ThetaBound.Ext.existsUnique_mul_of_isoMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:00.990941+00:00
-- url     : https://prove2.me/submissions/795091ae-c18b-406f-9901-efe1fe6e9816

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_d7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChange
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsFramedPointOfArcBaseChange
import Definitions.hex_61.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLetterRingBaseChange
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_da.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieFreePf
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BaseChangeHomTopBijective
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_fc.hex_08.Thm_GlobalTheory_ArcQ_FrUniq_isoMaps_iff
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ab.hex_85.Thm_GlobalTheory_GenericGenerated_gs_secOfIso
import Theorems.hex_06.hex_76.Thm_GlobalTheory_GenericSectionBasis_exists_inv_iso
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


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
open GlobalTheory GlobalTheory.ThetaBound GlobalTheory.ThetaBound.Ext
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.AbLaw.PerfOfModel
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {Y Y' : Scheme.{0}}
  {f : Y ⟶ Spec (CommRingCat.of R)} {f' : Y' ⟶ Spec (CommRingCat.of R')} {π : Y' ⟶ Y} {M : LB Y}
open Geo.Tor Formalism.L2.Pj
namespace GlobalTheory.ThetaBound.Ext
theorem _root_.solution {L' : LB Y'} (hM : M.IsLB) (hL' : L'.IsLB) {w : LB.Iso L' (M.pull π)}
    (hw : w.IsGen) (θ' : LB.Sec L') (θ : LB.Sec (M.pull π)) (h : IsoMaps w θ' θ)
    (hθ : ∀ σ : LB.Sec (M.pull π), ∃! a : R', ∀ i, σ.f i = constFn f' _ a * θ.f i) (σ' : LB.Sec L') :
    ∃! a : R', ∀ i, σ'.f i = constFn f' _ a * θ'.f i := by
  classical
  have unitCancel1 : ∀ {S : Type} [CommRing S] (u : Sˣ) (c a b x y : S), x = c * y → y = ↑u * b →
      x = ↑u * a → a = c * b := by
    intro S _ u c a b x y h1 h2 h3
    calc a = ↑u⁻¹ * (↑u * a) := (Units.inv_mul_cancel_left u a).symm
      _ = ↑u⁻¹ * (c * (↑u * b)) := by rw [← h3, h1, h2]
      _ = c * b := by rw [mul_left_comm, Units.inv_mul_cancel_left]
  have unitCancel2 : ∀ {S : Type} [CommRing S] (u : Sˣ) (c a b x y : S), a = c * b → y = ↑u * b →
      x = ↑u * a → x = c * y := by
    intro S _ u c a b x y h1 h2 h3
    rw [h3, h1, h2, mul_left_comm]
  have hMp : (M.pull π).IsLB := ReciprocityTheory.ChartRestriction.G.Geo.Tor.pull_isLB hM π
  obtain ⟨w', hw', hinv⟩ := GlobalTheory.GenericSectionBasis.exists_inv_iso w hw
  set σ : LB.Sec (M.pull π) := ReciprocityTheory.ChartRestriction.G.DVR.secOfIso σ' hw' hMp hL' with hσdef
  have hrel : ∀ (y : Y') (J : (M.pull π).ι) (k : L'.ι), y ∈ (M.pull π).U J → y ∈ L'.U k →
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs (𝟙 Y') y _ (σ.f J) =
          (ReciprocityTheory.ChartRestriction.G.Geo.Tor.gw w (𝟙 Y') y (J PUnit.unit) k).val *
            ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs (𝟙 Y') y _ (σ'.f k) ∧
        ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs (𝟙 Y') y _ (θ.f J) =
          (ReciprocityTheory.ChartRestriction.G.Geo.Tor.gw w (𝟙 Y') y (J PUnit.unit) k).val *
            ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs (𝟙 Y') y _ (θ'.f k) := by
    intro y J k hJ hk
    constructor
    · have hs := GlobalTheory.GenericGenerated.gs_secOfIso w' σ' hw' hMp hL' J k (𝟙 Y') y
        (TopologicalSpace.Opens.mem_inf.2 ⟨hJ, hk⟩)
      rw [hinv Y' (𝟙 Y') y k J (TopologicalSpace.Opens.mem_inf.2 ⟨hk, hJ⟩), inv_inv] at hs
      exact hs
    · exact (GlobalTheory.ArcQ.FrUniq.isoMaps_iff w θ' θ).mp h Y' (𝟙 Y') y (J PUnit.unit) k
        ((ReciprocityTheory.ChartRestriction.G.Geo.Tor.mem_pull).mp hJ) hk
  obtain ⟨a, ha, huniq⟩ := hθ σ
  have haP := (ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_eq_iff f' σ θ a).mp ha
  refine ⟨a, ?_, ?_⟩
  · refine (ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_eq_iff f' σ' θ' a).mpr ?_
    intro k y hk
    obtain ⟨j, hj⟩ := ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_chart hM (π y)
    have hJ : y ∈ (M.pull π).U (fun _ => j) := (ReciprocityTheory.ChartRestriction.G.Geo.Tor.mem_pull).mpr hj
    obtain ⟨h3, h2⟩ := hrel y (fun _ => j) k hJ hk
    exact unitCancel1 _ _ _ _ _ _ (haP (fun _ => j) y hJ) h2 h3
  · intro b hb
    have hbP := (ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_eq_iff f' σ' θ' b).mp hb
    apply huniq
    refine (ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_eq_iff f' σ θ b).mpr ?_
    intro J y hJ
    obtain ⟨k, hk⟩ := ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_chart hL' y
    obtain ⟨h3, h2⟩ := hrel y J k hJ hk
    exact unitCancel2 _ _ _ _ _ _ (hbP k y hk) h2 h3
end GlobalTheory.ThetaBound.Ext
