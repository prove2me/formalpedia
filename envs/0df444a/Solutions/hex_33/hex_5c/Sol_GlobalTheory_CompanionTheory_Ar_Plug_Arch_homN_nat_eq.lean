-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.Arch.homN_nat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:39:39.859561+00:00
-- url     : https://prove2.me/submissions/45c5ee6f-9114-42ba-809d-28936cbab4e6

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
import Theorems.hex_92.hex_05.Thm_Formalism_L2_Pj_dom_lact
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a0.hex_cd.Thm_GlobalTheory_AllWt_modelWt_congr
import Theorems.hex_38.hex_03.Thm_GlobalTheory_AllWt_modelWt_wtZ
import Theorems.hex_06.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_dom
import Theorems.hex_a4.hex_f4.Thm_GlobalTheory_Up_DivMetricPf_pnorm_lact
import Theorems.hex_e4.hex_e4.Thm_GlobalTheory_Up_DivMetricPf_pnorm_rmul
import Theorems.hex_1b.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_normFactor_leftAction_holds
import Theorems.hex_e3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_normFactor_rightBorel_holds
import Theorems.hex_8b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_lact
import Theorems.hex_f6.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_pnorm_rmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
namespace GlobalTheory.CompanionTheory.Ar.Plug.Arch
theorem _root_.solution {σ : c.F →+* ℂ} (V : Unf Xo c σ r) (hσ : GoodEmb c σ) (hV : IsUnf V) (x : ℝ)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hd : Dom a n) {g : Rul Xo c} (hg : g ∈ sec Xo c a n) {G : WTZ E}
    (hG : exZ Dw (wtZ a n) = exZ Dw G) {k : V.Comp} {x₁ : Frame (V.X k).Ψ r} (hx₁ : x₁ ∈ (V.X k).dom)
    {γ : GL (Fin r) E} (hγ : γ ∈ (V.X k).Γ) {b : Frame (V.X k).Ψ r} (hb : b ∈ Bor (V.X k).Ψ r) :
    GlobalTheory.AllWt.homN V x G g ⟨k, rmul (lact γ x₁) b⟩ = GlobalTheory.AllWt.homN V x G g ⟨k, x₁⟩ := by
  have hsec := hV.2.2.2.2.1 a n hd g hg k
  have hm : GlobalTheory.AllWt.modelWt V G k = laU V a n k := by
    rw [← GlobalTheory.AllWt.modelWt_congr V hσ hV hG, GlobalTheory.AllWt.modelWt_wtZ]
  have hl : lact γ x₁ ∈ (V.X k).dom := ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_lact _ hγ hx₁
  show _ * (V.X k).pnorm _ _ _ = _ * (V.X k).pnorm _ _ _
  rw [hm, GlobalTheory.Up.DivMetricPf.pnorm_rmul ReciprocityTheory.ChartRestriction.G.AR.Inst.normFactor_rightBorel_holds hsec hl hb,
    GlobalTheory.Up.DivMetricPf.pnorm_lact ReciprocityTheory.ChartRestriction.G.AR.Inst.normFactor_leftAction_holds hsec hγ hx₁]
end GlobalTheory.CompanionTheory.Ar.Plug.Arch
