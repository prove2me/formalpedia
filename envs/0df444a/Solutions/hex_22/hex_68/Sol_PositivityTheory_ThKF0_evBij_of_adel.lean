-- Prove2me | solution 1 for PositivityTheory.ThKF0.evBij_of_adel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:11:20.497085+00:00
-- url     : https://prove2.me/submissions/457b7459-af2d-4204-9662-a1b591f8d3d2

import Definitions.hex_39.hex_97.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ModelChangeOf
import Definitions.hex_1b.hex_ac.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MapEqOfSmul
import Definitions.hex_cb.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvAdel
import Theorems.hex_9d.hex_64.Thm_PositivityTheory_ThKF0_isEv_bij_of_adel
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
namespace PositivityTheory.ThKF0
theorem _root_.solution (hA : PositivityTheory.Mix.AdelSt) : EvBij := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ hM' =>
  isEv_bij_of_adel hA hP.base hP.herm hP.skew hP.good hM'
end PositivityTheory.ThKF0
