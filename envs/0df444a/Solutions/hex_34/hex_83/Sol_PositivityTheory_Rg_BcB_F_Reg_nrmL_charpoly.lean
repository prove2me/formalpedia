-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Reg.nrmL_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:44:24.139458+00:00
-- url     : https://prove2.me/submissions/9495a7e3-7c55-433f-a0cc-f52b257222cc

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Definitions.hex_3a.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PTranslAd
import Definitions.hex_88.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PPolEq
import Definitions.hex_bf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfTwist
import Definitions.hex_58.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestJ
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Definitions.hex_99.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_HasCompactSupportOfSection
import Definitions.hex_8d.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_NrmLCharpoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_d6.hex_3f.Thm_GlobalTheory_CompanionTheory_SuppFinTw_map_thF_of_not_split
import Theorems.hex_45.hex_a2.Thm_GlobalTheory_EulerTw_Comm_thF_ratF
import Theorems.hex_94.hex_68.Thm_GlobalTheory_EulerTw_Comm_thF_thF
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_48.hex_8c.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_cpt
import Theorems.hex_3d.hex_fc.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_map_cW
import Theorems.hex_be.hex_97.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_pFin_ratGL
import Theorems.hex_61.hex_fa.Thm_PositivityTheory_Rg_BcB_G8_poleq_norm
import Theorems.hex_d5.hex_6d.Thm_PositivityTheory_Rg_BcB_G8_translAd_holds
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
open PositivityTheory.Rg.Tf.Loc (twConj)
namespace PositivityTheory.Rg.BcB.F.Reg
theorem _root_.solution {w : Pl E} (hw : ¬ IsSplitAt w) {u : GL (Fin n) E} (hu : IsTransl u) (d : GL (Fin n) E)
    (x : GA E n) :
    (nrmL n w (GeneralLinearGroup.map (pLoc E w) (gFin (twConj (thetaA E n) x (ratGL E n d)) * (ratF E n u)⁻¹))).val.charpoly
      = (nrm d).val.charpoly.map (algebraMap E (w.adicCompletion E)) := by
  set c := GeneralLinearGroup.map (pFin E) x
  have h1 : GeneralLinearGroup.map (pLoc E w) (gFin (twConj (thetaA E n) x (ratGL E n d)) * (ratF E n u)⁻¹) =
      GeneralLinearGroup.map (pLoc E w) (c⁻¹ * ratF E n (d * u⁻¹) * thF E n c) := by
    rw [← adeleqof_cpt translAd_holds hu d x w, cpt, adeleqof_map_cW]
    congr 1
    rw [map_mul, map_inv, adeleqof_pFin_ratGL]
    rfl
  set r := ratF E n (d * u⁻¹) with hr0
  set s := ratF E n (thE E n (d * u⁻¹)) with hs0
  have hr : thF E n r = s := by
    rw [hr0, hs0]
    rw [GlobalTheory.EulerTw.Comm.thF_ratF]
  have h2 : (c⁻¹ * r * thF E n c) * thF E n (c⁻¹ * r * thF E n c) = c⁻¹ * ratF E n (nrm d) * c := by
    rw [← poleq_norm E n u hu d, map_mul (ratF E n), ← hr0, ← hs0, map_mul, map_mul, map_inv,
      GlobalTheory.EulerTw.Comm.thF_thF, hr]
    group
  have h3 : nrmL n w (GeneralLinearGroup.map (pLoc E w) (c⁻¹ * r * thF E n c)) =
      GeneralLinearGroup.map (pLoc E w) (c⁻¹ * ratF E n (nrm d) * c) := by
    have hz : ∀ g, thetaGL n (cj w) (GeneralLinearGroup.map (pLoc E w) g) = GeneralLinearGroup.map (pLoc E w) (thF E n g) := by
      intro g; rw [GlobalTheory.CompanionTheory.SuppFinTw.map_thF_of_not_split hw, thL, if_neg hw]
    rw [nrmL, if_neg hw, hz, ← map_mul, h2]
  rw [h1, h3, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj']
  rw [← Matrix.charpoly_map]
  rfl
end PositivityTheory.Rg.BcB.F.Reg
