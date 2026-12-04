-- Prove2me | solution 1 for CompanionTheory.D.Inhab.IsDataInh.isData_rank_two_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:56.424205+00:00
-- url     : https://prove2.me/submissions/ada09637-534f-4efd-a383-a7187d1895c4

import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_a0.hex_fc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_IsData
import Theorems.hex_91.hex_a0.Thm_CompanionTheory_D_Inhab_IsDataInh_haar_glev_last
import Theorems.hex_ec.hex_5e.Thm_CompanionTheory_D_Inhab_IsDataInh_isData_of_place
import Theorems.hex_6f.hex_ad.Thm_CompanionTheory_D_Inhab_IsDataInh_isPlace_rank_two_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.IsDataInh
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
namespace CompanionTheory.D.Inhab.IsDataInh
theorem _root_.solution (l0 : ℕ) :
    ∃ (X : ActualOps placeRankTwoOne.k placeRankTwoOne.r (z0 2 1) (z0 2 1) (π0 2 1) (π0 2 1)) (μ : Measure (Mt 2 1))
      (L : R.LevelData (Pr (RadSp placeRankTwoOne.k placeRankTwoOne.r (z0 2 1) (z0 2 1) (π0 2 1) (π0 2 1))) placeRankTwoOne.r)
      (st : Fr.Start (Pr (RadSp placeRankTwoOne.k placeRankTwoOne.r (z0 2 1) (z0 2 1) (π0 2 1) (π0 2 1)))),
      IsData placeRankTwoOne (z0 2 1) (z0 2 1) (π0 2 1) (π0 2 1) X μ L st l0 := by
  obtain ⟨μ, hμ⟩ := haar_glev_last 2 1
  obtain ⟨X, L, st, h⟩ := isData_of_place placeRankTwoOne _ _ _ _ isPlace_rank_two_one μ hμ l0
  exact ⟨X, μ, L, st, h⟩
end CompanionTheory.D.Inhab.IsDataInh
