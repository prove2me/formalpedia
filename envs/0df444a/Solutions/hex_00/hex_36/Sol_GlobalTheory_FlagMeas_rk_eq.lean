-- Prove2me | solution 1 for GlobalTheory.FlagMeas.rk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:03:09.972638+00:00
-- url     : https://prove2.me/submissions/0fcef00c-cbf1-410f-abd7-5de8a1df8906

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_bd.hex_f5.Thm_GlobalTheory_FlagMeas_frm_unit
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (x : I.GA) (N : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hN : N.FG) :
    rk (rho I x) N = Module.finrank ℚ I.E * rkK N := (Formalism.HN.plLat I.E (Fin I.n → I.E) (Fin I.n) (bas I) (frm I x) (frm_unit I x) N hN).2.1
end GlobalTheory.FlagMeas
