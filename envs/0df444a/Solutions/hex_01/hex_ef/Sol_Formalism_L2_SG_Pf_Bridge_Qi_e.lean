-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.Qi_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:38:00.44953+00:00
-- url     : https://prove2.me/submissions/c4adc596-f0ba-4f71-9f99-16fb4f8a3a2d

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Theorems.hex_5b.hex_64.Thm_Formalism_L2_SG_Pf_Bridge_c_ne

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ}
variable {F} {c : Fin r → ℂ}
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution (hT : TrHyp F Qm Qim c) (a : Fin r) : Qim *ᵥ F.e a = (c a)⁻¹ • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r a) := by
  have hc := c_ne hT a
  have h1 : F.e a = (c a)⁻¹ • (Qm *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r a)) := by
    rw [hT.he a, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hT.h1, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.Bridge
