-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierBase.trM_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:11:21.386969+00:00
-- url     : https://prove2.me/submissions/129d0604-1be4-42df-98b8-7aa12bda0158

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Theorems.hex_44.hex_87.Thm_Formalism_L2_SG_Pf_CarrierBase_trM_isom
import Theorems.hex_be.hex_1f.Thm_Formalism_L2_SG_Pf_CarrierBase_single_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierBase
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}
namespace Formalism.L2.SG.Pf.CarrierBase
theorem _root_.solution (F G : PtRepPf.Fr ε r k) (hT : F.T = G.T) :
    (trM F G)ᴴ * Formalism.REAL.Jm ε * trM F G = Formalism.REAL.Jm ε := by
  ext p q
  have h := trM_isom F G hT (Pi.single p 1) (Pi.single q 1)
  unfold hJ at h
  rw [← single_dot ((trM F G)ᴴ * Formalism.REAL.Jm ε * trM F G) p q, ← single_dot (Formalism.REAL.Jm ε) p q, ← h,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
end Formalism.L2.SG.Pf.CarrierBase
