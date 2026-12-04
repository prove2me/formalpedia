-- Prove2me | solution 1 for GlobalTheory.exists_unique_frMove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:12:33.970352+00:00
-- url     : https://prove2.me/submissions/aa545cbd-bc94-4d3f-9640-67663e4930e5

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_55.hex_f5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_CarriedGeneratorUnique
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Theorems.hex_1d.hex_b9.Thm_GlobalTheory_FrameMove_exists_carried_back
import Theorems.hex_de.hex_23.Thm_GlobalTheory_FrameMove_exists_carried_forth
import Theorems.hex_91.hex_9f.Thm_GlobalTheory_FrameMove_Carried_mul_iff
import Theorems.hex_5f.hex_74.Thm_GlobalTheory_FrameMove_isTanAt_push
import Theorems.hex_19.hex_c9.Thm_GlobalTheory_FrameMove_exists_isTanAt
import Theorems.hex_8c.hex_77.Thm_GlobalTheory_FrameMove_isEigAt_iff
import Theorems.hex_15.hex_c7.Thm_GlobalTheory_FrameMove_isCombAt_iff
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_63.hex_09.Thm_GlobalTheory_LevelMoveTest_frMove_unique
import Theorems.hex_f6.hex_82.Thm_GlobalTheory_LevelMoveTest_pinned_isIso
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_50.hex_f0.Thm_GlobalTheory_SemiAbelianTripleChecks_sabMap_ext
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_00.hex_84.Thm_GlobalTheory_iso_eq_of_maps_along_section
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open FrameMove
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), ∀ (ρ : Xo.X ⟶ Xo.X) (ν : SABMap Xo.univ.t Xo.univ.t ρ), ρ ≫ Xo.s = Xo.s → ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S), (∃ y' : FrPt Xo c S, FrMove ρ ν y y') ∧ ∀ y' y'' : FrPt Xo c S, ∀ ν' : SABMap Xo.univ.t Xo.univ.t ρ, ν'.φ = ν.φ → FrMove ρ ν y y' → FrMove ρ ν' y y'' → y' = y'' := by
  intro E _ _ _ H Dw l Xo c ρ ν hρ S _ _ y
  have hL := Xo.univ.t.PP.isLB
  refine ⟨?_, fun y' y'' ν' hν h' h'' => ?_⟩
  · obtain ⟨w, gw₁, rw₁, cw₁⟩ := ν.lin
    have cond : (fst (Over.mk y.x) Xo.univ.t.G).left ≫ y.x =
        (snd (Over.mk y.x) Xo.univ.t.G).left ≫ Xo.univ.t.G.hom := pullback.condition
    obtain ⟨q, q₁, q₂⟩ : ∃ q : Gx y.x ⟶ Gx (y.x ≫ ρ),
        q ≫ (fst (Over.mk (y.x ≫ ρ)) Xo.univ.t.G).left = (fst (Over.mk y.x) Xo.univ.t.G).left ∧
        q ≫ (snd (Over.mk (y.x ≫ ρ)) Xo.univ.t.G).left = (snd (Over.mk y.x) Xo.univ.t.G).left ≫ ν.φ :=
      ⟨pullback.lift (fst (Over.mk y.x) Xo.univ.t.G).left ((snd (Over.mk y.x) Xo.univ.t.G).left ≫ ν.φ) (by
        show _ ≫ y.x ≫ ρ = _
        rw [← Category.assoc, cond, Category.assoc, Category.assoc, ν.cart.1.w]),
        pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    haveI := LevelMoveTest.pinned_isIso ν y.x q q₁ q₂
    have hw := (isGen_iff w).1 gw₁
    obtain ⟨σ, hσ⟩ := exists_carried_forth hL hL hw q₂ y.s
    refine ⟨⟨y.x ≫ ρ, by rw [Category.assoc, hρ, y.x_over], fun τ i => y.u τ i ≫ ν.φ,
      fun τ i => isTanAt_push ν (y.tan τ i), fun τ i => (isEigAt_iff ν τ (y.tan τ i)).2 (y.eig τ i),
      fun τ v' hv' he' => ?_, σ, fun s' => ?_⟩, rfl, fun _ _ => rfl, q, w, q₁, q₂, ⟨gw₁, rw₁, cw₁⟩,
      fun i' i W _ h₀ h₁ h₂ => fn_ext fun z hz => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := exists_isTanAt ν hv'
      exact (existsUnique_congr fun a => isCombAt_iff ν (y.tan τ) a hv).2
        (y.basis τ v hv ((isEigAt_iff ν τ hv).1 he'))
    · obtain ⟨t, ht⟩ := exists_carried_back hL hL hw q₂ s'
      exact (existsUnique_congr fun a => ht.mul_iff hL hL q₂ hσ q₁ (toΓ S a)).2 (y.gen t)
    · have hi' : ν.φ ((snd (Over.mk y.x) Xo.univ.t.G).left z) ∈ Xo.univ.t.PP.L.U i' := mem_pull.1 (h₀ hz).1
      have hi : (snd (Over.mk y.x) Xo.univ.t.G).left z ∈ Xo.univ.t.PP.L.U i := (h₀ hz).2
      refine (gs_appLE q _ W h₁ (𝟙 _) z hz _).trans (Eq.trans ?_ (gs_mul _ z W hz _ _).symm)
      refine (hσ _ (𝟙 _) z i' i hi' hi).trans (congrArg₂ (· * ·) ?_ (gs_res _ z h₂ hz _).symm)
      refine Eq.trans ?_ (gs_appLE _ _ W h₀ (𝟙 _) z hz _).symm
      exact (gs_unit (𝟙 _ ≫ (snd (Over.mk y.x) Xo.univ.t.G).left) z _ (h₀ hz) _).symm
  · obtain rfl := SemiAbelianTripleChecks.sabMap_ext ν' ν hν
    refine LevelMoveTest.frMove_unique ν' (fun w w' hw hw' => ?_) y y' y'' h' h''
    exact iso_eq_of_maps_along_section (S := Xo.X) (exists_chart hL)
      (fun p => (exists_chart hL (ν'.φ p)).elim fun j hj => ⟨fun _ => j, mem_pull.2 hj⟩)
      Xo.univ.t.G.hom (eSec Xo.univ.t.G) (Over.w η[Xo.univ.t.G])
      (firstFiveLaws.1.globalFns _ _ (ObjDim.isAbelianScheme Xo.univ)).2 hw.1 hw'.1 hw.2.1 hw'.2.1
end GlobalTheory
