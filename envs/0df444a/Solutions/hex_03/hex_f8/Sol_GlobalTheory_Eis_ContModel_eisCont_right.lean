-- Prove2me | solution 1 for GlobalTheory.Eis.ContModel.eisCont_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:57.642338+00:00
-- url     : https://prove2.me/submissions/eb13fbee-36b9-411e-ab24-a42327036645

import Mathlib
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConstOneMemCuspFormsOfAnisotropic
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_62.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__ExistsNotEisContinues_c582e5c24844cc0f
import Theorems.hex_0e.hex_6d.Thm_GlobalTheory_Eis_ContModel_isEisFamily_flat
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_b2.hex_8d.Thm_GlobalTheory_Core_Rk_IP_hasIwasawa_Khat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5d.hex_97.Thm_GlobalTheory_Eis_EisValueAt_eisCont_eq
import Theorems.hex_85.hex_7c.Thm_GlobalTheory_Eis_IsEisExt_eisValueAt
import Theorems.hex_52.hex_ca.Thm_GlobalTheory_Eis_IsEisFamily_analyticOnNhd_flat
import Theorems.hex_49.hex_35.Thm_GlobalTheory_Eis_IsEisFamily_eisValueAt
import Theorems.hex_8d.hex_aa.Thm_GlobalTheory_Eis_IsEisHolExt_eisValueAt
import Theorems.hex_f3.hex_0c.Thm_GlobalTheory_Eis_SphConv_continuousOn_eis
import Theorems.hex_5e.hex_b8.Thm_GlobalTheory_Eis_SphConv_isEisFamily_flat
import Theorems.hex_b4.hex_06.Thm_GlobalTheory_Eis_continuous_flat
import Theorems.hex_9b.hex_59.Thm_GlobalTheory_Eis_flat_mem
import Theorems.hex_8b.hex_ce.Thm_GlobalTheory_Eis_sphConv
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_cd.hex_67.Thm_GlobalTheory_LFun_Bounded_differentiableOn
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Filter Topology Set Metric MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.ContModel
variable {D : D7} {V : HSp D} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle} {s₁ : ℂ} {φ : GA D (dblSp V) → ℂ}
namespace GlobalTheory.Eis.ContModel
theorem _root_.solution (ha : IsMaj V a) (hμ : IsHeckeChar D μ) (hφ : φ ∈ degPS V a μ s₁) :
    (∀ s ∈ rightOf (V.rank / 2), eisCont V (flat V a φ s₁) s = eis V (flat V a φ s₁ s)) ∧
    (∀ g, DifferentiableOn ℂ (eisCont V (flat V a φ s₁) · g) (rightOf (V.rank / 2))) ∧
    ContinuousOn (fun x : ℂ × GA D (dblSp V) => eisCont V (flat V a φ s₁) x.1 x.2) (rightOf (V.rank / 2) ×ˢ univ) := by
  have hI := GlobalTheory.Core.Rk.IP.hasIwasawa_Khat D V a ha
  have h := isEisFamily_flat ha hμ hφ
  have e : ∀ s ∈ rightOf (V.rank / 2), eisCont V (flat V a φ s₁) s = eis V (flat V a φ s₁ s) := fun s hs =>
    (h.eisValueAt h.analyticOnNhd_flat hs).eisCont_eq
  refine ⟨e, fun g => (h.analyticOnNhd_flat g).differentiableOn.congr fun s hs => congrFun (e s hs) g, ?_⟩
  exact ((sphConv D V a hI).continuousOn_eis hI (continuous_flat hI hφ).continuousOn
    fun s _ => flat_mem hI hφ s).congr fun x hx => congrFun (e _ hx.1) _
end GlobalTheory.Eis.ContModel
