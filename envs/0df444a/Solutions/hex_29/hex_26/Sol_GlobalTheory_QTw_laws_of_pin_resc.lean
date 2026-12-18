-- Prove2me | solution 1 for GlobalTheory.QTw.laws_of_pin_resc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:44:12.30211+00:00
-- url     : https://prove2.me/submissions/b5e29521-02b8-4bdf-8629-f65ce20faede

import Mathlib
import Definitions.hex_66.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegralLawAtTwistOfFactorisationStatement
import Definitions.hex_33.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegralLawLastStepsOfLocalFactoriStatement
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFiniteCellsAtTwistPlacesOfLocalFactorisatiStatement
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombSmulLeft
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RescOne
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_71.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTwistPlaceLawsOfRootOfUnityRescaling
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4d.hex_ff.Thm_GlobalTheory_QTw_RescTest_laws_of_qpinU
import Theorems.hex_26.hex_54.Thm_GlobalTheory_T_seeSawFiniteCells_at_twistPlaces_of_localFactorisation
import Theorems.hex_2d.hex_9f.Thm_GlobalTheory_T_seeSawIteratedIntegralLawLastSteps_of_localFactorisation
import Theorems.hex_7d.hex_ba.Thm_GlobalTheory_T_seeSawIteratedIntegralLaw_at_twist_of_factorisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.AdForm ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QTw
namespace GlobalTheory.QTw
theorem _root_.solution : ∀ (D : D7) (c : Comm D) (v : VCom c) (t : Tup c) (w : VTup t), c.Is → t.Is → v.Is → WeilOK (t := t) v → QPinU v w → QLaw v w ∧ QLast v w ∧ QFin v w :=
  fun D c v t w hc ht hv hW h =>
    GlobalTheory.QTw.RescTest.laws_of_qpinU v (fun w₀ h₀ =>
      ⟨GlobalTheory.T.seeSawIteratedIntegralLaw_at_twist_of_factorisation D c v t w₀ hc ht hv hW h₀, GlobalTheory.T.seeSawIteratedIntegralLawLastSteps_of_localFactorisation D c v t w₀ hc ht hv hW h₀, GlobalTheory.T.seeSawFiniteCells_at_twistPlaces_of_localFactorisation D c v t w₀ hc ht hv hW h₀⟩) w h
end GlobalTheory.QTw
