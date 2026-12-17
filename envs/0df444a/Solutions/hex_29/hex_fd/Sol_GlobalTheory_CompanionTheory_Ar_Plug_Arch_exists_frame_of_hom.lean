-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.Arch.exists_frame_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:04:10.421207+00:00
-- url     : https://prove2.me/submissions/88fd92aa-e6f0-4bcb-898a-f76992fff6b4

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AevalMemWeightZeroSections
import Definitions.hex_a8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentNormConstantModelsStatement
import Definitions.hex_ff.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompatStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_53.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginComponentSectionsStatement
import Definitions.hex_06.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodEmbeddingComponentSectionsStatement
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnReadingIntegerExponentSection
import Definitions.hex_0e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OfRealRpowNegLe
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_28.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormTowerBound
import Theorems.hex_d9.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_eq_of_hasVal
import Theorems.hex_95.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_aeval_ne_zero
import Theorems.hex_2c.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_mem_mcPts
import Theorems.hex_86.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_hasVal_hom
import Theorems.hex_69.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_nA_coef
import Theorems.hex_c8.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_modelWt_eq_laZ
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_de.hex_d2.Thm_GlobalTheory_Adelic_projSys_birational
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_06.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_dom
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_0f.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Plug_ArchimedeanSections_over_unique
import Theorems.hex_d7.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Test_gauge_mul
import Theorems.hex_83.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Test_secZ_eq
import Theorems.hex_4c.hex_d3.Thm_GlobalTheory_CompanionTheory_Relay_component_norm_constant_models
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_2f.hex_57.Thm_GlobalTheory_T_component_norm_constant_models
import Theorems.hex_58.hex_69.Thm_GlobalTheory_T_tower_weight_of_zero
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ad.hex_0c.Thm_P2M_Formalism_L2_Pj_abelian__LamLetters_lines_26966aa7cf41
import Theorems.hex_2c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062
import Theorems.hex_41.hex_e9.Thm_PI_FdFjNearSup_W_nfac_pos
import Theorems.hex_ea.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_nfac_pos
import Theorems.hex_4d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_nfac_pos
import Theorems.hex_b2.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_nfac_pos
import Theorems.hex_ed.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_nfac_pos
import Theorems.hex_48.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_flowTermNormDecay_nfac_pos
import Theorems.hex_f4.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_over_unique
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.Arch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
variable {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {h : GenFrEx Xo c} {e : Comp Xo c → Rul Xo c}
  {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {SS : Finset ℕ}
  {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y SS RM Fx}
namespace GlobalTheory.CompanionTheory.Ar.Plug.Arch
theorem _root_.solution [DecidableEq (CMType H)] (hG : Top.Given) (hL : CompLaws U h e) (x : ℝ)
    (hx : ∀ σ, GoodEmb c σ → ∀ k (τ : E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = x)
    (Fr : Small.GenFrame Or) (Z : Comp Xo c) (Rd : Reading Fr h Z) (u : GlobalTheory.AllWt.Weight Dw) {f : Rul Xo c}
    (hf : f ∈ GlobalTheory.AllWt.secZ Xo c (GlobalTheory.AllWt.exOf Dw u 0)) :
    ∃ uu : MRing RM.ι, Small.IsFormOff (mCoordIdeal RM.y) uu ∧ ∀ {σ : c.F →+* ℂ}, GoodEmb c σ → ∀ k, Over (U σ) (e Z) k →
      ∀ ψ : RM.Ω →+* ℂ, (∀ t, ψ (Or.𝔐.cst t) = σ t) → ∃ y' ∈ ((U σ).X k).dom,
        (∀ a : WZ E, ∃ w : ℂ, w ≠ 0 ∧ ∀ g ∈ Rec.secZ Xo c a, rdU (U σ) g k y' = w * ψ (Rd.φ (evC h Z g))) ∧
        (∏ ρ, (Or.sing ρ).h (fun p => ψ (RM.y p)) ^ nOf u (some ρ)) *
            GlobalTheory.AllWt.homN (U σ) x (GlobalTheory.AllWt.wtOf Dw u 0) f ⟨k, y'⟩ =
          ‖ψ (gauge Rd u)‖ * ‖ψ (Rd.φ (evC h Z f))‖ := by
  obtain ⟨uu, huu, hread⟩ := GlobalTheory.T.component_norm_constant_models hG E H Dw l Xo c r U h e hL x hx O β Y SS RM Sys Fx Or Fr Z Rd
  refine ⟨uu, huu, fun {σ} hσ k hk ψ hψ => ?_⟩
  have hz := mem_mcPts RM.y RM.arith.2.1.2.2 ψ
  have hv : ∀ t, Small.HasVal RM.y 0 (Or.𝔐.cst t) (fun p => ψ (RM.y p)) (σ t) := fun t => by
    rw [← hψ]
    exact hasVal_hom RM.y RM.birational RM.arith.2.1.2.2 0 _ ψ
  have h0 := hread σ _ hz hv (aeval_ne_zero RM.y huu ψ)
  rw [show goodOf c σ = σ from if_pos hσ] at h0
  obtain ⟨k', hk', y', hy', hall⟩ := h0
  obtain rfl : k' = k := GlobalTheory.CompanionTheory.Ar.Plug.ArchimedeanSections.over_unique hL hσ hk' hk
  have hpos : ∀ n' : Option (RootIx Dw) → ℤ, 0 < ∏ ρ, (Or.sing ρ).h (fun p => ψ (RM.y p)) ^ n' (some ρ) := fun n' =>
    Finset.prod_pos fun ρ _ => zpow_pos ((Or.sing ρ).pos _ hz.1) _
  have hnf : ∀ la, ((U σ).X k').pnorm la (fun _ => 1) y' = ((U σ).X k').nfac la y' := fun la => by
    show ‖(1 : ℂ)‖ * _ = _
    rw [norm_one, one_mul]
    rfl
  refine ⟨y', hy', fun a => ?_, ?_⟩
  · obtain ⟨θ, hθ, hθf⟩ := hall a (nA Dw a) (nA_coef RM a)
    have hθ0 : θ ≠ 0 := by
      rw [← norm_pos_iff, hθ, hnf]
      exact mul_pos (mul_pos (hpos _) (Real.exp_pos _)) (ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra.nfac_pos _ hy' _)
    have hT : ((∏ i, Rd.t i ^ Rec.exZ Dw a i : (RM.Ω)ˣ) : RM.Ω) * ∏ ρ, Or.e ρ ^ (-nA Dw a (some ρ)) ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.2 fun ρ _ => zpow_ne_zero _ (Or.lines ρ).1)
    refine ⟨ψ (((∏ i, Rd.t i ^ Rec.exZ Dw a i : (RM.Ω)ˣ) : RM.Ω) * ∏ ρ, Or.e ρ ^ (-nA Dw a (some ρ))) / θ,
      div_ne_zero ((map_ne_zero ψ).2 hT) hθ0, fun g hg => ?_⟩
    have e1 := eq_of_hasVal ((hθf g hg).1 hσ)
    rw [Rd.rd_eq a g hg] at e1
    rw [div_mul_eq_mul_div, eq_div_iff hθ0, mul_comm (rdU (U σ) g k' y'), e1, map_mul, map_mul, map_mul]
    ring
  · obtain ⟨h1, -, -, h4, -⟩ := GlobalTheory.T.tower_weight_of_zero E H Dw l Xo c RM u
    obtain ⟨θ, hθ, hθf⟩ := hall (GlobalTheory.AllWt.wtOf Dw u 0).1 (nOf u) (fun j => by rw [h1]; exact h4 j)
    have hf' : f ∈ Rec.secZ Xo c (GlobalTheory.AllWt.wtOf Dw u 0).1 := GlobalTheory.CompanionTheory.Ar.Plug.Test.secZ_eq u ▸ hf
    have e1 := eq_of_hasVal ((hθf f hf').1 hσ)
    rw [← GlobalTheory.CompanionTheory.Ar.Plug.Test.gauge_mul Rd u hf, map_mul] at e1
    have e2 := congrArg norm e1
    rw [norm_mul, norm_mul, hθ, hnf] at e2
    rw [← e2]
    show _ * (GlobalTheory.AllWt.lieFacZ Dw x (GlobalTheory.AllWt.wtOf Dw u 0) * (‖rdU (U σ) f k' y'‖ *
      ((U σ).X k').nfac (GlobalTheory.AllWt.modelWt (U σ) (GlobalTheory.AllWt.wtOf Dw u 0) k') y')) = _
    rw [modelWt_eq_laZ]
    show _ = _ * Rec.lieFacZ Dw x (GlobalTheory.AllWt.wtOf Dw u 0).1 * _ * _
    have : GlobalTheory.AllWt.lieFacZ Dw x (GlobalTheory.AllWt.wtOf Dw u 0) = Rec.lieFacZ Dw x (GlobalTheory.AllWt.wtOf Dw u 0).1 := rfl
    rw [this]
    ring
end GlobalTheory.CompanionTheory.Ar.Plug.Arch
