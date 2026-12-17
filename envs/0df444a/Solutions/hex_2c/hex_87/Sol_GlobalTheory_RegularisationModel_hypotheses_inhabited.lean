-- Prove2me | solution 1 for GlobalTheory.RegularisationModel.hypotheses_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:09:12.197063+00:00
-- url     : https://prove2.me/submissions/f617936d-d681-4c8c-90e6-769efeff7780

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_fd.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExph
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_34.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviNonnegOfIsPshExt_b6f40d586e7d0cd9
import Theorems.hex_9b.hex_7d.Thm_GlobalTheory_RegularisationModel_isFormPsh_const
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_eb.hex_c9.Thm_GlobalTheory_ChernReg_exists_isExph
import Theorems.hex_35.hex_db.Thm_GlobalTheory_CxPts_compactSpace
import Theorems.hex_b0.hex_08.Thm_GlobalTheory_CxPts_t2Space_cxPts_of_isProjOver
import Theorems.hex_a9.hex_a0.Thm_GlobalTheory_IsArithVar_compactSpace
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_Points_PtsOver_compactSpace
import Theorems.hex_58.hex_69.Thm_GlobalTheory_ProjPos_fubiniStudy_weight_pullback_closed_immersion_strictPos
import Theorems.hex_b5.hex_59.Thm_GlobalTheory_ProjPos_fubiniStudy_weight_pullback_isSmooth
import Theorems.hex_5d.hex_76.Thm_GlobalTheory_ShFam_isKaehlerForm_curvForm
import Theorems.hex_00.hex_a4.Thm_P2M_GlobalTheory_ProjVar_Var___str_261d75583395
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_85.hex_85.Thm_ReciprocityTheory_AnForm_A_isPsh_sup_thm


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
open AlgebraicGeometry CategoryTheory Set Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.Published
open ReciprocityTheory.AnForm.A (IsPsh IsLeviPsh isPsh_iff_isLeviPsh_thm isPsh_sup_thm)
open scoped ContDiff
open GlobalTheory GlobalTheory.RegularisationModel
open GlobalTheory.ProjVar GlobalTheory.TrueGeo
namespace GlobalTheory.RegularisationModel
theorem _root_.solution (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) :
    CompactSpace (CxPts Y.str σ) ∧ T2Space (CxPts Y.str σ) ∧
      ∃ (a : ChartForm Y.str σ Y.dim) (E : ChartMap Y.str σ Y.dim), IsKaehlerForm (AnRead.all Y.str σ Y.dim) a ∧
        IsExph a E ∧ IsClosedForm (AnRead.all Y.str σ Y.dim) a ∧
        IsFormPsh (AnRead.all Y.str σ Y.dim) a fun _ => ((0 : ℝ) : EReal) := by
  have ha := isKaehlerForm_curvForm (ProjPos.fubiniStudy_weight_pullback_isSmooth Y.ι Y.ι_str (AnRead.all Y.str σ Y.dim))
    (ProjPos.fubiniStudy_weight_pullback_closed_immersion_strictPos _ _ _)
  obtain ⟨E, hE⟩ := exists_isExph F Y σ _ ha
  exact ⟨CxPts.compactSpace σ Y.isProjOver, CxPts.t2Space_cxPts_of_isProjOver σ Y.isProjOver, _, E, ha, hE, ha.1,
    isFormPsh_const ha 0⟩
end GlobalTheory.RegularisationModel
