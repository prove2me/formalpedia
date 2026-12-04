-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.wc_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:31:05.892072+00:00
-- url     : https://prove2.me/submissions/75e92ca9-52e1-4c68-8e2b-9e9dda01ff60

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_SG_Pf_Bridge_wc_inv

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
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution {H Hi : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε)
    (hHi : H * Hi = 1) (hiH : Hi * H = 1)
    (he : ∀ a, H *ᵥ F.e a = F.e a) (hf : ∀ a, H *ᵥ F.fd a = F.fd a) (hz : H *ᵥ F.z = F.z)
    (hM : mW F H ∈ Matrix.unitaryGroup (Fin k) ℂ) (y : Fin n → ℂ) :
    wc F (H *ᵥ y) = mW F H *ᵥ wc F y := by
  have h1 := wc_inv F hH hHi he hf hz (H *ᵥ y)
  rw [Matrix.mulVec_mulVec, hiH, Matrix.one_mulVec] at h1
  have hU : mW F H * (mW F H)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  rw [h1, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.Bridge
