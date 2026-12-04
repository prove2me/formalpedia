-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointPinJB.piLoc_comp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:29:32.002561+00:00
-- url     : https://prove2.me/submissions/281338fc-4697-4689-9e7b-b919c713be96

import Mathlib
import Definitions.hex_a4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPin
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_99.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinJB
import Theorems.hex_be.hex_a2.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_hlocU_inv
import Theorems.hex_58.hex_19.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_matQ_unitary
import Theorems.hex_ad.hex_91.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_matQ_mul
import Theorems.hex_2a.hex_a8.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_matQ_one
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_f7.hex_c5.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_uj_of_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPinJB
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
  Formalism.L2.SG.Pf.Carrier.JointQuot Formalism.L2.SG.Pf.Carrier.JointPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Carrier.JointPinJB
theorem _root_.solution {w0 : D.what₂.Word} {v : InfinitePlace X.B.I.F} {g : Formalism.REAL.UJ (X.B.I.ε v)}
    (hg : g ∈ HlocU X w0 v) :
    (X.piLoc w0 v (matQ (X.B.I.ε v) (X.wfr w0 v) (uMat g))).comp
      (X.piLoc w0 v (matQ (X.B.I.ε v) (X.wfr w0 v) (uMat g⁻¹))) = 1 := by
  have hU := (X.piLoc_type w0 v).2.2.1
  rw [← hU.1.2 _ (Formalism.L2.SG.Pf.IdBlocks2.Geo.uj_of_unitary (matQ_unitary hg)) _
    (Formalism.L2.SG.Pf.IdBlocks2.Geo.uj_of_unitary (matQ_unitary (hlocU_inv hg))), ← matQ_mul (hlocU_inv hg) g,
    mul_inv_cancel, matQ_one, hU.1.1]
end Formalism.L2.SG.Pf.Carrier.JointPinJB
