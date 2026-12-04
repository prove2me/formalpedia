-- Prove2me | solution 1 for GlobalTheory.ArcSpecialise.specialise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:54:29.678704+00:00
-- url     : https://prove2.me/submissions/952b98b7-7d53-44a1-a156-78322afc0220

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_f6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothOfRelativeDimensionOfGeneric
import Definitions.hex_16.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DvrAdmissibleBaseAndPowerSeriesEvalUniformiser
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPsiOnBasicOpen
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUSpecialises
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcDataSpecialiseAtUniformiser
import Theorems.hex_d9.hex_1d.Thm_GlobalTheory_ArcSpecialise_level_specialises
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_9a.hex_c7.Thm_GlobalTheory_ArcSpecialise_pmaps_psiOn
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_e3.hex_aa.Thm_GlobalTheory_GenericDim_smoothOfRelativeDimension_of_generic
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_60.hex_10.Thm_GlobalTheory_arcWit_psiOn_basicOpen
import Theorems.hex_ed.hex_8f.Thm_GlobalTheory_exists_polAV_genericFibre
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_23.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRel_transfer
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_cf.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_rigIso_congr
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open NumberField ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om)
open GlobalTheory.ArcTransport (unitStk GtRel)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} {a : ArcIn D l β O' b} {R R' : Type} [CommRing R]
  [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'} {f : O' →+* R} {u : R} {χ : Sp R ⟶ Y.X}
set_option maxHeartbeats 1600000
namespace GlobalTheory.ArcSpecialise
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) (hT : TwistBaseChangeStatement) (hU : UnifBaseChangeSt) (h5 : Laws5)
    (hR : AdmBase R I) (hR' : AdmBase R' I') (hf : Function.Injective f) (W : ArcWit Y a I f u χ)
    (hχ : χ ≫ Y.s = spMap f ≫ spMap b) (g : R →+* R') (hI : I.map g ≤ I') (hu : g u ≠ 0)
    (hj : Set.range (jK R' ≫ spMap g ≫ χ) ⊆ Set.range Y.j)
    (hS : ∀ (F : Type) [Field F] (i : R' →+* F), Function.Injective i → ∃ σ : R →+* PowerSeries F,
      Function.Injective σ ∧ (∀ x, σ (f x) = PowerSeries.C (i (g (f x)))) ∧
      ∀ r, PowerSeries.constantCoeff (σ r) = i (g r)) :
    Nonempty (ArcWit Y a I' (g.comp f) (g u) (spMap g ≫ χ)) := by
  letI := H.starRing
  obtain ⟨PP', cub, sym, adj, prim, m₁, hm₁⟩ := sabPull CubePf.cubePull (spMap g) W.t
  let t' : SAB H (Sp R') := ⟨(Over.pullback (spMap g)).obj W.t.G, IsSemiAbelian.pullback _ W.t.G W.t.semi,
    OAct.pullback _ W.t.G W.t.act, PP', cub, sym, adj, prim⟩
  let m₀ : SABMap t' W.t (spMap g) := m₁
  have hm₀ : m₀.φ = pullback.fst W.t.G.hom (spMap g) := hm₁
  obtain ⟨m', hm'⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ W.m m₀
  have dimG : SmoothOfRelativeDimension W.P.A.g W.t.G.hom := by
    have := W.t.semi.smooth
    have := W.t.semi.geomConnected
    refine GenericDim.smoothOfRelativeDimension_of_generic R W.t.G _ ?_
    have := W.P.U.gen_hom
    exact (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (isGrpPullback_of_iso W.P.U.gen).1
      W.P.A.smoothDim
  have dimG' : SmoothOfRelativeDimension W.P.A.g t'.G.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (IsPullback.of_hasPullback _ _) dimG
  obtain ⟨A', eA, oA', dA, mE, tA, extA₀⟩ := exists_polAV_genericFibre E H D l Xo c O β Y R' _ t' m' hj _ dimG'
  have hbc : (Iso.refl t'.G).hom.left ≫ pullback.fst W.t.G.hom (specOf g) = pullback.fst W.t.G.hom (spMap g) :=
    Category.id_comp _
  obtain ⟨wL, heL, gL, rL⟩ := rigIso_congr W.P.bundle m₀.cm m₀.lin (hbc.trans hm₀.symm) (e := specOf g) m₀.base.symm
  have wA : LBIso (A'.L.pull eA.hom.left) (W.P.U.LG.L.pull (pullback.fst t'.G.hom (jK R') ≫
      (Iso.refl t'.G).hom.left ≫ pullback.fst W.t.G.hom (specOf g))) :=
    LBIso.trans (pull_isLB A'.isLB _) (pull_isLB t'.PP.isLB _) (pull_isLB W.P.U.LG.isLB _) tA
      (LBIso.chartPull (h := pullback.fst t'.G.hom (jK R')) (Geo.Tor.chartPullPull _ _ _ rfl)
        (chartPullSame W.P.U.LG.L _ (fun _ => (Iso.refl t'.G).hom.left ≫ pullback.fst W.t.G.hom (specOf g)) _ _
          fun _ => rfl) ⟨wL, gL⟩)
  have hu₀ : u ≠ 0 := fun h => hu (by rw [h, map_zero])
  obtain ⟨ψW, hψW⟩ := arcWit_psiOn_basicOpen E H D l Xo c O β Y O' b a R I f hf u hu₀ χ W
  have hgen : (specOf g).base (genericPoint (Spec (CommRingCat.of R'))) ∈
      (PrimeSpectrum.basicOpen u : (Spec (CommRingCat.of R)).Opens) := by
    rw [genericPoint_eq_bot_of_affine]
    exact hu
  have mR : IsMonHom (Iso.refl t'.G).hom := by show IsMonHom (𝟙 _); infer_instance
  obtain ⟨D', hD, U', hLG, hgenU, hPU⟩ := hU R R' I I' hR hR' g hI W.P.D W.P.A W.t.G W.t.semi W.P.U _ ⟨ψW⟩ hgen t'.G
    (Iso.refl _) mR A' dA eA mE wA PP' wL heL gL rL
  have extA : ∀ x, (Over.pullback (jK R')).map (t'.act.toRingAct.act x) ≫ U'.gen.hom = U'.gen.hom ≫ oA'.act x := by
    intro x
    rw [hgenU]
    exact extA₀ x
  obtain ⟨mod', oD', xl, el, lin', w0'⟩ := h5.oLinBaseChange R R' I I' hR hR' g W.P.D W.P.A W.t.G W.P.U t'.G (Iso.refl _) mR
    A' D' hD U' hPU (𝓞 E) W.P.oD W.P.oA W.t.act.toRingAct W.P.lin t'.act.toRingAct
    (fun x => (Category.comp_id _).trans (Category.id_comp _).symm) oA' extA
  let P' : PELUnif I' t' := { D := D', mod := mod', oD := oD', A := A', oA := oA', U := U', bundle := hLG, lin := lin'
                              w0 := w0' H.w0 W.P.w0 }
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := W.spec
  set Φ := hD.e.hom.left ≫ pullback.fst W.P.D.toPre.P.A.hom (specOf g) with hΦ
  have gD := (isGen_iff hD.w).1 hD.w_gen
  have g0 := (isGen_iff W.w).1 s2
  obtain ⟨w', T⟩ := exists_comp W.P.D.toPre.P.isLB W.w hD.w g0 gD a.D₀.P.isLB D'.toPre.P.isLB
  have he' : eSec D'.toPre.P.A ≫ Φ ≫ W.φ = spMap (g.comp f) ≫ eSec a.D₀.P.A := by
    rw [← Category.assoc, hD.he, Category.assoc, W.he, spMap_comp, Category.assoc]
  let xe' : D'.toPre.X ≃ₗ[𝓞 E] W.P.D.toPre.X := { hD.xe with map_smul' := xl }
  have gpB : IsGrpPullback D'.toPre.P.A W.P.D.toPre.P.A (spMap g) Φ := pull_grp hD
  have hxe : ∀ y, hD.xe (xe'.symm (W.e y)) = W.e y := fun y => xe'.apply_symm_apply _
  refine ⟨⟨t', m', P', Φ ≫ W.φ, he', w', W.e.trans xe'.symm, (gpB.comp s1).congr (spMap_comp f g).symm rfl,
    (isGen_iff w').2 (T.pgen_comp W.P.D.toPre.P.isLB g0 gD), ?_, fun x => ?_, fun y => ?_,
    fun F _ _ _ _ uF ha huF => ?_⟩⟩
  · have r₀ := (maps_iff W.w _ (fun _ => eSec a.D₀.P.A) _ W.P.D.toPre.rig a.D₀.rig (spMap f) _
      (rigPull_le W.φ (spMap f) W.he a.D₀.P.L) (fun _ => rfl)).1 s3
    have r₁ := (maps_iff hD.w _ (fun _ => eSec W.P.D.toPre.P.A) _ D'.toPre.rig W.P.D.toPre.rig (specOf g) _
      (rigPull_le Φ (specOf g) hD.he W.P.D.toPre.P.L) (fun _ => rfl)).1 hD.w_rig
    have r₂ := T.pmaps_comp W.P.D.toPre.P.isLB (fun _ => hD.he) r₀ r₁
    rw [← spMap_comp] at r₂
    exact (maps_iff w' _ (fun _ => eSec a.D₀.P.A) _ D'.toPre.rig a.D₀.rig (spMap (g.comp f)) _
      (rigPull_le (Φ ≫ W.φ) (spMap (g.comp f)) he' a.D₀.P.L) (fun _ => rfl)).2 r₂
  · have e₁ : (oD'.onB.act x).left ≫ Φ = Φ ≫ (W.P.oD.onB.act x).left := by
      have e₀ := congrArg (fun z => z.left ≫ pullback.fst W.P.D.toPre.P.A.hom (specOf g)) (el x)
      have e₂ : ((Over.pullback (specOf g)).map (W.P.oD.onB.act x)).left ≫
          pullback.fst W.P.D.toPre.P.A.hom (specOf g) = pullback.fst _ _ ≫ (W.P.oD.onB.act x).left :=
        pullback.lift_fst _ _ _
      simp only [Over.comp_left, Category.assoc, e₂] at e₀
      simpa only [hΦ, Category.assoc] using e₀
    show (oD'.onB.act x).left ≫ Φ ≫ W.φ = (Φ ≫ W.φ) ≫ (a.oa.onB.act x).left
    rw [← Category.assoc, e₁, Category.assoc, s4 x, Category.assoc]; rfl
  · show (D'.toPre.c (xe'.symm (W.e y))).left ≫ Φ ≫ W.φ = spMap (g.comp f) ≫ (a.D₀.c y).left
    rw [← Category.assoc, hD.c_pr, hxe, Category.assoc, s5 y, spMap_comp, Category.assoc]
  · let i : R' →+* F := (algebraMap (FractionRing R') F).comp (algebraMap R' _)
    have hi : Function.Injective i := (algebraMap (FractionRing R') F).injective.comp (IsFractionRing.injective R' _)
    have h0 : i (g u) ≠ 0 := (map_ne_zero_iff i hi).2 hu
    refine ⟨fun y => ?_, fun yF hyF k p₀ s hs q₀ q x e₁ e₂ e₃ e₄ => ?_⟩
    · let U : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen u
      obtain ⟨zo, hz⟩ : ∃ zo : Sp F ⟶ U.toScheme, zo ≫ U.ι = specOf (i.comp g) :=
        ⟨IsOpenImmersion.lift U.ι (specOf (i.comp g)) (by
          rintro _ ⟨p, rfl⟩
          rw [Scheme.Opens.range_ι]
          have hp : PrimeSpectrum.asIdeal (R := F) p = ⊥ := @Ideal.eq_bot_of_prime _ _ _ (PrimeSpectrum.isPrime _)
          intro hm
          have hm' : i (g u) ∈ PrimeSpectrum.asIdeal (R := F) p := hm
          rw [hp] at hm'
          exact h0 hm'), IsOpenImmersion.lift_fac _ _ _⟩
      obtain ⟨pt, pm⟩ := pmaps_psiOn hD ψW (jFK (R := R') F) zo (hz.trans ((spMap_comp g i).trans
        ((congrArg (· ≫ spMap g) (spMap_comp _ _)).trans (Category.assoc _ _ _)))) (xe'.symm (W.e y))
      have k := hψW F (i.comp g) zo hz ha y
      rw [← hxe y] at k
      rw [huF]
      exact (genRel_transfer T W.P.D.toPre.P.isLB D'.toPre.P.isLB (fun _ => pt) pm _ _).1 k
    · obtain ⟨σ, σ₁, σ₂, σ₃⟩ := hS F i hi
      refine level_specialises hL hL₂ hT hR hR' W hχ mR hPU T σ σ₁ (fun x => (σ₂ x).trans (congrArg _ (ha x).symm)) σ₃
        huF (huF ▸ h0) yF hyF k p₀ s hs q₀ q x e₁ ?_ (fun z z' hz => ?_) ?_
      · rw [e₂]; exact hxe _
      · obtain rfl : z' = xe'.symm (W.e z) := hD.xe.injective (hz.trans (hxe z).symm)
        exact e₃ z
      · have e₅ : x.left ≫ U'.gen.inv.left ≫ pullback.fst t'.G.hom (jK R') ≫ m'.φ = yF ≫ s.left ≫ Y.m.φ := e₄
        rw [hm', hm₀, ← hbc] at e₅
        rw [← e₅]
        simp only [Category.assoc]
end GlobalTheory.ArcSpecialise
