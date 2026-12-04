-- Prove2me | solution 1 for GlobalTheory.ArcQ.hasSum_generator_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:28:37.260045+00:00
-- url     : https://prove2.me/submissions/fb26684f-4c91-48ca-b1e1-a2d7b9d42cc8

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
import Theorems.hex_0e.hex_bc.Thm_GlobalTheory_GenRatio_exists_cut_gen
import Theorems.hex_83.hex_80.Thm_GlobalTheory_GenRatio_pullsToMul_gs
import Theorems.hex_75.hex_8a.Thm_GlobalTheory_GenRatio_cut_arc
import Theorems.hex_11.hex_a4.Thm_GlobalTheory_GenRatio_cut_complex
import Theorems.hex_e7.hex_19.Thm_GlobalTheory_GenRatio_const_eq
import Theorems.hex_21.hex_59.Thm_GlobalTheory_GenRatio_exists_val_ne
import Theorems.hex_dc.hex_46.Thm_GlobalTheory_GenRatio_exists_hasSum_div
import Theorems.hex_15.hex_48.Thm_GlobalTheory_GenRatio_exists_ratio
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_d1.hex_bc.Thm_GlobalTheory_Conv_mem_convLaurent_of_summable
import Theorems.hex_6d.hex_e8.Thm_GlobalTheory_Conv_sumsAt_iff
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_FramedBaseChange_spec_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_6e.hex_7d.Thm_GlobalTheory_theta_generates_along_arc
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory.GenRatio
namespace GlobalTheory.ArcQ
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (Ha : HolArc Y σ a χ W Fu) [Algebra c.F ℂ⸨X⸩] (y : FrPt Xo c ℂ⸨X⸩) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR ℂ)) (th : a.D₀.P.L.Sec) (Θ : ThetaDat Ha th) (p : TRing c.F) (j : Sp p.R ⟶ Xo.XF c) (y₀ : FrPt Xo c p.R) (φ : p.R →ₐ[c.F] ℂ⸨X⸩) (y₁ : FrPt Xo c ℂ⸨X⸩) (G : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ⸨X⸩) (s : ℂ⸨X⸩), (∀ x : c.F, algebraMap c.F ℂ⸨X⸩ x = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (R := ℂ) (σ x))) → χ ≫ Y.s = spMap (PowerSeries.C (R := ℂ)) ≫ spMap (σ.comp β) → Mono (spMap β) → PushInvertible Y.t.G Y.t.PP.L → ThNZ th → IsArcFr W e th (HahnSeries.ofPowerSeries ℤ ℂ) y → OpenChart j y₀ → FrMap φ y₀ y₁ → FrChg G s y₁ y → ∃ T : ℝ, ∀ w : ℂ, T < w.im → ∀ (ψ : p.R →ₐ[c.F] CAt σ) (yw₁ yw : FrPt Xo c (CAt σ)) (Gw : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) (CAt σ)) (sw : CAt σ), (∀ f : p.R, HasSum (fun m : ℤ => (φ f).coeff m * eTwoPi w ^ m) (toC (ψ f))) → FrMap ψ y₀ yw₁ → yw.x = Fu.u Ha.i (Ha.Pw w) → AnGen Fu Ha.i (Ha.Pw w) yw (fun z => thetaChar (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h.mulVec z)) Θ.κ → FrChg Gw sw yw₁ yw → HasSum (fun m : ℤ => (s).coeff m * eTwoPi w ^ m) (toC sw) := by
  intro hL hL2 E _ _ _ H Dw l Xo c σ _ _ O _ β Y a χ W g ty Fu Ha _ y e th Θ p j y₀ φ y₁ G s hal hχ hmono hPI hth harc hj
    hφ hchg
  by_cases hne : ∃ (w : ℂ) (ψ : p.R →ₐ[c.F] CAt σ),
      ∀ f : p.R, HasSum (fun m : ℤ => (φ f).coeff m * eTwoPi w ^ m) (toC (ψ f))
  swap
  · exact ⟨0, fun w _ ψ _ _ _ _ h => (hne ⟨w, ψ, h⟩).elim⟩
  obtain ⟨v, ψ₀, hv⟩ := hne
  have conv : ∀ f, φ f ∈ Conv.convLaurent := fun f =>
    Conv.mem_convLaurent_of_summable (Conv.eTwoPi_ne_zero v) (hv f).summable
  obtain ⟨z, t', m1, m2, φG, zj, zx, φb, φ1, φ2, -, θ, w1, w2, σ', s1, θ2, ⟨σ0, fam, θ', hexp, hpull, hH0, hHEq⟩,
    r1, r2, i1, i2, ps, hc⟩ := harc
  obtain ⟨hA, hB⟩ := GlobalTheory.theta_generates_along_arc hL.globalFns hL.secBaseChange Y a χ W
  obtain ⟨σ1, -, -, -, -, huniq, -, -, ⟨w₂, hw₂⟩, hrest⟩ := hA (fam 0) ((hB th).2 (fam 0) hpull hth _)
  obtain rfl : σ0 = σ1 := huniq σ0 fam rfl hexp
  obtain ⟨⟨V, s₀, hV, hgen⟩, hr⟩ := (hrest w₂ hw₂.1).2 hPI
  obtain ⟨r, hr⟩ := hr V s₀ hV hgen
  obtain ⟨w₀, h₀⟩ := Reg.ChartInhab.exists_rigIso Y.m0.toSABMap
  obtain ⟨w₁, h₁⟩ := Reg.ChartInhab.exists_rigIso Y.m
  obtain ⟨u, ju, hu⟩ := exists_val_ne hth
  obtain ⟨z₀, rfl⟩ := Ha.onto u
  have hw0 : Ha.T < ((Ha.T + 1 : ℝ) * Complex.I : ℂ).im := by simp
  obtain ⟨fr₀, hfr₀⟩ := Θ.frame _ hw0
  obtain ⟨κ, -, -, onB, hmain⟩ := Ha.theta th σ0 fam Θ.bas Θ.S Θ.h Θ.τ Θ.c₁ Θ.c₂ w₂ w₁ w₀
    ⟨ju, fun h0 => hu (by
      rw [h0]
      by_cases h : ⊤ ≤ (show Sp ℂ ⟶ _ from (Ha.ex₀ z₀).b.left) ⁻¹ᵁ a.D₀.P.L.U ju
      · exact (dif_pos h).trans ((congrArg _ (map_zero _)).trans (map_zero _))
      · exact dif_neg h)⟩
    hexp hpull Θ.sympl Θ.ker Θ.per Θ.half₁ Θ.half₂ hw₂ h₁ h₀ ⟨_, fr₀, hw0, hfr₀⟩
  obtain rfl : κ = Θ.κ := const_eq Ha.hol_b (onB _ hw0) (Θ.onB _ hw0) z₀ ju hu
  obtain ⟨T', hT'⟩ := hmain V s₀ r.val hV hgen.1 hr
  obtain ⟨w, hw, hθ⟩ := pullsToMul_gs W.m W.P.U.LG W.P.bundle w₂ hw₂ σ0 θ' θ hH0 hHEq r.val hr
  have cK := cut_arc hL.globalFns h₀ h₁ _ W.m θ r.val w hw hθ y.s m1 m2 φG zj zx φb φ1 φ2 w1 w2 σ' s1 θ2 r1 r2 i1 i2 ps hc
  have hz : z = spMap φ.toRingHom ≫ j := by
    apply pullback.hom_ext
    · rw [zx, Category.assoc, hj.2.1, hchg.1, hφ.1]
    · rw [← cancel_mono (spMap β), Category.assoc, Category.assoc, Category.assoc, reassoc_of% hj.2.2]
      have e₁ : Y.j ≫ Y.s = pullback.snd _ _ ≫ spMap β := by
        rw [Model.j, Category.assoc, pullback.condition, reassoc_of% Y.jQ_over]
      rw [← e₁, reassoc_of% zj, hχ, ← FramedBaseChange.spec_comp, ← FramedBaseChange.spec_comp,
        ← FramedBaseChange.spec_comp, ← FramedBaseChange.spec_comp]
      congr 1
      exact RingHom.ext fun x => (hal (β x)).symm.trans (φ.commutes (β x)).symm
  subst hz
  have hpt : spMap φ.toRingHom (IsLocalRing.closedPoint ℂ⸨X⸩) ∈ (j ≫ Y.j) ⁻¹ᵁ V :=
    (congrArg (fun q => q (IsLocalRing.closedPoint ℂ⸨X⸩) ∈ V) zj).mpr (hV (x := spMap _ _) trivial)
  obtain ⟨_, ⟨h, rfl⟩, hh, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 PrimeSpectrum.isBasis_basic_opens hpt
  have hh0 : φ h ≠ 0 := fun h0 => hh (show φ h ∈ IsLocalRing.maximalIdeal _ from h0 ▸ zero_mem _)
  obtain ⟨b, n, hb⟩ := exists_ratio hL.secBaseChange h₀ h₁ hgen.1 j y₀ hj.2.1 h hle
  have eK := (hb _ φ hh0.isUnit).2 y₁ y G s _ hφ hchg cK
  have hrc : (HahnSeries.ofPowerSeries ℤ ℂ r.val : ℂ⸨X⸩) ∈ Conv.convLaurent := by
    obtain ⟨x, hx, -⟩ := hT' ((T' + 1 : ℝ) * Complex.I) (by simp)
    exact Conv.mem_convLaurent_of_summable (Conv.eTwoPi_ne_zero _) (Conv.sumsAt_iff.1 hx).summable
  obtain ⟨T, hT⟩ := exists_hasSum_div n (conv b) (conv h) hrc hh0
    (r.isUnit.map (HahnSeries.ofPowerSeries ℤ ℂ)).ne_zero eK
  refine ⟨max T (max T' Ha.T), fun ω hω ψ yw₁ yw Gw sw hψ hm hx hgenw hcw => ?_⟩
  simp only [max_lt_iff] at hω
  obtain ⟨ρ, hρ, hval⟩ := hT' ω hω.2.1
  obtain ⟨hψh, hfin⟩ := hT ω hω.1 _ _ _ (hψ b) (hψ h) (Conv.sumsAt_iff.1 hρ)
  obtain ⟨hVw, hbw⟩ := hb _ ψ (IsUnit.mk0 (toC (ψ h)) hψh)
  have hxw : (spMap ψ.toRingHom ≫ j) ≫ pullback.fst _ _ = yw.x := by rw [Category.assoc, hj.2.1, hcw.1, hm.1]
  obtain ⟨a', ha', -⟩ := exists_cut_gen h₀ h₁ hgen.1 hxw hVw yw.gen
  obtain ⟨fr, hfr, hs⟩ := hgenw
  have hsn : (spMap ψ.toRingHom ≫ j) ≫ pullback.snd _ _ = spMap (algebraMap c.F (CAt σ)) := by
    rw [Category.assoc, hj.2.2, ← FramedBaseChange.spec_comp]
    congr 1
    exact RingHom.ext fun x => ψ.commutes x
  have ea : toC a' = ρ := by
    refine cut_complex hL2.secTwist (z := spMap ψ.toRingHom ≫ j) (x := yw.x) hxw hVw yw.gen ha' ρ ?_
    intro pt f k₁ k k₀ a₁ a₂ a₃ a₄ a₅
    have ov : (f ≫ Y.m0.toSABMap.φ) ≫ Xo.univ.t.G.hom = Fu.u Ha.i (Ha.Pw ω) := by
      rw [Category.assoc, Y.m0.toSABMap.cart.1.w, reassoc_of% a₃]
      exact (Category.assoc _ _ _).symm.trans (hxw.trans hx)
    obtain ⟨ζ, hζ⟩ := Fu.ex_onto Ha.i _ (Ha.period ω hω.2.2) (Over.homMk _ ov)
    have hζ' : f ≫ Y.m0.toSABMap.φ = (Fu.ex Ha.i (Ha.Pw ω) ζ).left := (congrArg (fun q => q.left) hζ).symm
    have hU : ⊤ ≤ (Fu.ex Ha.i (Ha.Pw ω) ζ).left ⁻¹ᵁ Xo.univ.t.PP.L.U k₀ := by
      rw [← hζ']
      exact fun q hq => mem_pull.1 (a₅ hq).1
    refine (hval fr hfr ζ f k₁ k k₀ hζ' (by rw [reassoc_of% a₃]; exact hsn) a₄ a₅).trans (congrArg _ ?_)
    refine Eq.trans ?_ (congrArg (ρ * ·) (hs k₀ ζ pt (a₂.symm.trans hζ') a₁ hU)).symm
    ring
  refine hfin _ ?_
  rw [← ea]
  exact hbw yw₁ yw Gw sw a' hm hcw ha'
end GlobalTheory.ArcQ
