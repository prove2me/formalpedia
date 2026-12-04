-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.zhat_conj_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:01.007501+00:00
-- url     : https://prove2.me/submissions/8739588b-4185-4fef-b303-4ba4211bcce1

import Mathlib
import Definitions.hex_c6.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeOrbVec
import Definitions.hex_1e.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeOf
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_84.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeOrbVecAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_d3.hex_ed.Thm_Formalism_L2_SG_Pf_Bridge_fixed_left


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {n : ℕ} {ε : Fin n → Bool} {r : ℕ}
namespace Formalism.L2.SG.Pf.Carrier
theorem _root_.solution {f f' : Fin (r + 1) → Fin n → ℂ} {G H Hi H' : Matrix (Fin n) (Fin n) ℂ}
    (hH : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε) (hHi : H * Hi = 1)
    (hf : ∀ a, H *ᵥ f a = f a) (hf' : ∀ b, H' *ᵥ f' b = f' b) :
    RealObj.Zhat ε f f' (Hi * G * H') = RealObj.Zhat ε f f' G := by
  ext a b
  show hJ ε (f a) ((Hi * G * H') *ᵥ f' b) = hJ ε (f a) (G *ᵥ f' b)
  rw [← Matrix.mulVec_mulVec, hf' b, ← Matrix.mulVec_mulVec,
    ← Bridge.fixed_left hH (hf a) (Hi *ᵥ (G *ᵥ f' b)), Matrix.mulVec_mulVec, hHi, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.Carrier
