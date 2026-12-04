-- Prove2me | solution 1 for GlobalTheory.PlaceInt.Ext.integral_of_frMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:53:35.279483+00:00
-- url     : https://prove2.me/submissions/783ade68-df34-4526-af9d-c69cb362b780

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_75.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_IntegralThetaSectionExistsAndBaseChange
import Definitions.hex_da.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieFreePf
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_f7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralFramedPointBaseChangeCdvrTransitiv
import Theorems.hex_72.hex_a7.Thm_GlobalTheory_PlaceInt_Ext_existsUnique_mul_pull
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_PlaceInt_Ext_existsUnique_mul_of_isoMaps
import Theorems.hex_e6.hex_9b.Thm_GlobalTheory_PlaceInt_Ext_exists_eigenbasis_pullback
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_cd.Thm_Formalism_L2_Pj_int_val
import Theorems.hex_28.hex_ab.Thm_Formalism_L2_Pj_pull_sec
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_9c.hex_4d.Thm_GlobalTheory_ArcQ_FrBC_dual_alg
import Theorems.hex_a3.hex_18.Thm_GlobalTheory_ArcQ_FrBC_dual_comp
import Theorems.hex_d5.hex_4b.Thm_GlobalTheory_ArcQ_FrBC_exists_isoMaps_cancel
import Theorems.hex_0c.hex_53.Thm_GlobalTheory_ArcQ_FrUniq_dual_alg
import Theorems.hex_28.hex_5f.Thm_GlobalTheory_ArcQ_FrUniq_dual_comp
import Theorems.hex_be.hex_76.Thm_GlobalTheory_ArcQ_FrUniq_tie_iff
import Theorems.hex_85.hex_37.Thm_GlobalTheory_ArcQ_FrUniq_tie_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_ChartPush_gs_appLE
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_94.hex_2b.Thm_GlobalTheory_FramedBaseChange_dual_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_84.hex_43.Thm_GlobalTheory_Frames_Glue_chart_le
import Theorems.hex_a6.hex_01.Thm_GlobalTheory_Frames_Glue_dual_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_Reg_ChartInhab_exists_comp_rig
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_SecGlue_gs_appLE
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a7.hex_d6.Thm_GlobalTheory_SegreCoord_gs_appLE
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_98.hex_3a.Thm_P2M_GlobalTheory_ArcBaseChange_spMap_comp__a94d35b87423
import Theorems.hex_9e.hex_b7.Thm_P2M_GlobalTheory_ArcQ_FrBC_spMap_comp__8e7780417328
import Theorems.hex_32.hex_0e.Thm_P2M_GlobalTheory_ConstLie_spMap_comp__3c46dab742c0
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.Ext
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
namespace GlobalTheory.PlaceInt.Ext
theorem _root_.solution (T T' : CDVR) (io : c.F →+* T.Fr) (iT : T.Fr →+* T'.Fr) (φ : T.V →+* T'.V)
    (hφ : ∀ a, algebraMap T'.V T'.Fr (φ a) = iT (algebraMap T.V T.Fr a)) :
    letI := io.toAlgebra
    letI := (iT.comp io).toAlgebra
    ∀ (ψ : T.Fr →ₐ[c.F] T'.Fr) (y : FrPt Xo c T.Fr) (y' : FrPt Xo c T'.Fr), ψ.toRingHom = iT → FrMap ψ y y' →
      Integral T io y → Integral T' (iT.comp io) y' := by
  let _ := io.toAlgebra
  let _ := (iT.comp io).toAlgebra
  intro ψ y y' hψ hm ⟨G, t, m1, m2, ⟨ub, u₁, u₂, u₃, u₄⟩, θ, hθ, w1, w2, σ, s1, θ2, a1, a2, a3, a4, a5, a6⟩
  let _ := φ.toAlgebra
  have inj : Function.Injective (algebraMap T.V T'.V) := fun a b h => IsFractionRing.injective T.V T.Fr
    (iT.injective ((hφ a).symm.trans ((congrArg _ h).trans (hφ b))))
  have : FaithfulSMul T.V T'.V := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have : Module.Flat T.V T'.V := inferInstance
  obtain ⟨hx, hu, pm, hs, hf, ha⟩ := hm
  let G' := PullbackSections.sabT Out.CubePf.cubePull (spMap φ) G
  let m : SABMap G' G (spMap φ) := PullbackSections.sabM Out.CubePf.cubePull (spMap φ) G
  obtain ⟨t', ⟨n⟩⟩ : ∃ t' : SAB H (Sp T'.Fr), Nonempty (SABMap t' t (spMap ψ.toRingHom)) :=
    ⟨_, ⟨PullbackSections.sabM Out.CubePf.cubePull (spMap ψ.toRingHom) t⟩⟩
  have hι : ψ.toRingHom.comp (algebraMap T.V T.Fr) = (algebraMap T'.V T'.Fr).comp φ :=
    RingHom.ext fun a => by rw [hψ]; exact (hφ a).symm
  have hio : spMap (algebraMap T'.V T'.Fr) ≫ spMap φ = spMap ψ.toRingHom ≫ spMap (algebraMap T.V T.Fr) := by
    rw [← FrBC.spMap_comp', ← FrBC.spMap_comp', hι]
  obtain ⟨w0, r0⟩ := exists_rigIso n
  obtain ⟨m1', e₁, -⟩ := exists_comp_rig m1 n y'.x hx a1 r0
  obtain ⟨m2', e₂, -⟩ := exists_comp_rig m2 n _ hio a2 r0
  have T₀ := (FrUniq.tie_iff m1 m2 θ y.s).1 ⟨w1, w2, σ, s1, θ2, a1, a2, a3, a4, a5, a6⟩
  have T₁ := FrUniq.tie_pull m1 m2 θ y.s n m1' m2' hx hio e₁ e₂ y'.s pm hs hf (fun Z r z j hz => by
    have hle := FramedBaseChange.chart_le pm hs (fun _ => j)
    rw [← ha _ hle, gs_appLE pm _ _ hle r z hz]) T₀
  obtain ⟨w1', w2', σ', s1', θ2', r1, r2, i1, i2, p2, hg⟩ := (FrUniq.tie_iff m1' m2' θ y'.s).2 T₁
  obtain ⟨m', e₃⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ m m2'
  obtain ⟨w, θ', rw', iw⟩ := pull_sec G G' m θ
  have pw : PullSec m.φ θ (thfPull G.PP.L m.φ θ) := fun _ _ => rfl
  obtain ⟨w', r', i'⟩ := FrBC.exists_isoMaps_cancel m m' m2' rfl e₃ rw' r2 iw pw i2 p2
  have := G.semi.smooth
  have := G.semi.separated
  have := G.semi.quasiCompact
  have := G.act.hom
  have : CompactSpace G.G.left := QuasiCompact.compactSpace_of_compactSpace G.G.hom
  choose χ hχ using fun τ a => int_val c T io τ a
  have hχ' : ∀ τ a, algebraMap T'.V T'.Fr (algebraMap T.V T'.V (χ τ a)) = (iT.comp io) (embK c τ a) :=
    fun τ a => (hφ _).trans (congrArg iT (hχ τ a))
  choose ub' v₁ v₂ v₃ v₄ using fun τ => exists_eigenbasis_pullback (V' := T'.V) G.G G.act.act (χ τ) (ub τ) (u₁ τ)
    (fun i a => u₂ τ i a _ (hχ τ a)) fun w hw he => u₃ τ w hw fun a z hz => by
      obtain rfl : z = χ τ a := IsFractionRing.injective T.V T.Fr (hz.trans (hχ τ a).symm)
      exact he a
  refine ⟨G', t', m1', m', ⟨ub', v₁, fun τ i a z hz => ?_, fun τ w hw he => v₃ τ w hw fun a => he a _ (hχ' τ a),
    fun τ i => ?_⟩, θ', ?_, w1', w', σ', s1', _, r1, r', i1, i', fun _ _ => rfl, hg⟩
  · obtain rfl : z = algebraMap T.V T'.V (χ τ a) :=
      IsFractionRing.injective T'.V T'.Fr (hz.trans (hχ' τ a).symm)
    exact v₂ τ i a
  · obtain ⟨u', b₁, b₂⟩ := u₄ τ i
    have b₃ : u' ≫ t.G.hom = spMap (algebraMap T.Fr (DualNumber T.Fr)) := by
      have : Epi (CommRingCat.ofHom (algebraMap T.V T.Fr)) := IsLocalization.epi (nonZeroDivisors T.V) T.Fr
      have : Mono (spMap (algebraMap T.V T.Fr)) := Scheme.Spec.map_mono (CommRingCat.ofHom _).op
      refine (cancel_mono (spMap (algebraMap T.V T.Fr))).1 ?_
      have k : (ub τ i).left ≫ G.G.hom = spMap (algebraMap T.V (DualNumber T.V)) := Over.w (ub τ i)
      rw [Category.assoc, ← m2.cart.1.w, ← Category.assoc, b₂]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) k).trans (FrBC.dual_alg _))
    have sq : (spMap (dualMap ψ.toRingHom) ≫ u') ≫ t.G.hom =
        spMap (algebraMap T'.Fr (DualNumber T'.Fr)) ≫ spMap ψ.toRingHom := by
      rw [Category.assoc, b₃, FrBC.dual_alg]
    have l₁ : n.cart.1.lift _ _ sq ≫ n.φ = _ := n.cart.1.lift_fst _ _ _
    have l₂ := n.cart.1.lift_snd _ _ sq
    have fin : ∀ v : Sp (DualNumber T'.V) ⟶ G'.G.left, v ≫ m.φ = spMap (dualMap φ) ≫ (ub τ i).left →
        v ≫ G'.G.hom = spMap (algebraMap T'.V (DualNumber T'.V)) →
        n.cart.1.lift _ _ sq ≫ m'.φ = spMap (dualMap (algebraMap T'.V T'.Fr)) ≫ v := by
      intro v k₁ k₂
      have e₄ : m'.φ ≫ m.φ = n.φ ≫ m2.φ := e₃.symm.trans e₂
      have e₅ : m'.φ ≫ G'.G.hom = _ := m'.cart.1.w
      refine m.cart.1.hom_ext ?_ ?_
      · show (_ ≫ m'.φ) ≫ m.φ = (_ ≫ v) ≫ m.φ
        rw [Category.assoc, Category.assoc, k₁, e₄, ← Category.assoc, l₁, Category.assoc, b₂, ← Category.assoc,
          ← Category.assoc, ← FrBC.dual_comp, ← FrBC.dual_comp, hι]
      · rw [Category.assoc, Category.assoc, k₂, e₅, ← Category.assoc, l₂, FrBC.dual_alg]
    refine ⟨n.cart.1.lift _ _ sq, ?_, fin _ (v₄ τ i) (Over.w (ub' τ i))⟩
    rw [e₁, ← Category.assoc, l₁, Category.assoc, b₁, hu]
  · exact existsUnique_mul_of_isoMaps G.PP.isLB G'.PP.isLB rw'.1 θ' _ iw
      (existsUnique_mul_pull G.PP.isLB m.cart.1 θ hθ)
end GlobalTheory.PlaceInt.Ext
