-- Prove2me | solution 1 for PositivityTheory.ThKEst.annih
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:31:34.572645+00:00
-- url     : https://prove2.me/submissions/96656b63-2a16-4f13-a3dc-20ed17811b4c

import Definitions.hex_31.hex_27.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumB
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_5e.hex_5e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSum
import Theorems.hex_a1.hex_d7.Thm_Formalism_FrobeniusOrbits_SplitK_exists_ne_one
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_39.hex_11.Thm_GlobalTheory_CompanionTheory_AdeleAnn_unitary_and_annihilator_eq
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0e.hex_cd.Thm_GlobalTheory_SplitWeil_HasConductor_exists_ne_one
import Theorems.hex_c3.hex_b8.Thm_GlobalTheory_StdCharFromIsStd_exists_ne_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_7b.hex_45.Thm_UpperTheory_Reformulated_B_UnitaryAnnihilator_unitary_and_annihilator_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst
theorem _root_.solution : Annih := fun F _ _ ψ hψ u hu => by
  obtain ⟨c, hc⟩ := (GlobalTheory.CompanionTheory.AdeleAnn.unitary_and_annihilator_eq F ψ hψ.1
    (fun h => by
      obtain ⟨x, hx⟩ := GlobalTheory.StdCharFromIsStd.exists_ne_one hψ
      exact hx (by rw [h]; rfl)) hψ.2.1).2 u fun a => hu _ ⟨a, rfl⟩
  exact ⟨c, hc.symm⟩
end PositivityTheory.ThKEst
