-- Prove2me | solution 1 for GlobalTheory.MidVacLat.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:22:37.526899+00:00
-- url     : https://prove2.me/submissions/5c90632d-23f0-4f6b-98db-8e41aa28c354

import Mathlib
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualImageAdelicPointWittCoreStatement
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_ce.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataStepLattice
import Theorems.hex_28.hex_27.Thm_GlobalTheory_MidVacLat_isLatVac_move
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_27.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx3_bot
import Theorems.hex_fb.hex_8c.Thm_Formalism_FourierDecayAlt_P_Mx4_bot
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_80.hex_ca.Thm_Formalism_MainNotions_LatticeVariant_chain
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_44.hex_ba.Thm_GlobalTheory_SDFrameLattice_isSelfDualC_of_isSDFrame
import Theorems.hex_da.hex_4d.Thm_GlobalTheory_T_selfDual_image_adelicPoint_wittCore
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
noncomputable section
open GlobalTheory GlobalTheory.MidVacLat
variable {D : D7}
namespace GlobalTheory.MidVacLat
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (Kc : Formalism.MainNotions.G.Consts) (Yd : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl Kc Yd cX) (W : RealPack ex) (u : D.what₂.Word) (f : FamCh W u), PkHyp W → f.RowOK → ∀ v : VCom f.c, v.Is → VTie f v → ∀ (n : ℕ) (G : Fin n → GLoc v) (pl : Fin n ≃ (pk W).Pg), GPin G → GRead f G pl → ∀ j, j + 1 < D.R.m → ∀ d₀, IsDG W j ((pk W).MY (j + 1)) ((pk W).ΛY (j + 1)) ((pk W).βY (j + 1)) ((pk W).vac j) d₀ → ∃ (M : GlobalTheory.FinPl.Lat (Yc D j)) (M' : GlobalTheory.FinPl.Lat (Yc D (j + 1))), IsSelfDualC (Yc D j) M ∧ IsSelfDualC (Yc D (j + 1)) M' ∧ GlobalTheory.FinPl.Moves (Yc D j) (f.g.b j) ((pk W).ΛY j) M (fun _ => True) ∧ GlobalTheory.FinPl.Moves (Yc D (j + 1)) (f.g.b (j + 1)) ((pk W).ΛY (j + 1)) M' (fun _ => True) ∧ GlobalTheory.FinPl.Vac f.c.ψ _ _ M M' (fun _ => True) ((pk W).ωY W.P.A3.A.μ0 j (f.g.b j, f.g.b (j + 1)) ((pk W).vac j)) := by
  intro D L hT Gi Gl Kc Yd cX ex W u f hPk hRow v hv hVT n G pl hGP hGR j hj d₀ hd₀
  have hLev := hPk.bot.hyp.2.2.2.1.lev
  have sd0 : IsSelfDualC (Yc D j) ((pk W).ΛY j) :=
    GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hLev.βY j (by omega))
  have sd1 : IsSelfDualC (Yc D (j + 1)) ((pk W).ΛY (j + 1)) :=
    GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hLev.βY (j + 1) hj)
  obtain ⟨M, hM, hmv⟩ := (GlobalTheory.T.selfDual_image_adelicPoint_wittCore D _ _ sd0).1 (f.g.b j)
  obtain ⟨M', hM', hmv'⟩ := (GlobalTheory.T.selfDual_image_adelicPoint_wittCore D _ _ sd1).1 (f.g.b (j + 1))
  have hWe := W.Q.charW.base.chain.ωY W.P.A3.A.μ0 j hj
  have hvth := hd₀.2.1.2.theta
  have hvlat := hd₀.2.1.2.lat
  exact ⟨M, M', hM, hM', hmv _, hmv' _, hWe.om_pres _ _ hvth,
    isLatVac_move hWe sd0 hM sd1 hM' (hmv _) (hmv' _) hvth hvlat⟩
end GlobalTheory.MidVacLat
