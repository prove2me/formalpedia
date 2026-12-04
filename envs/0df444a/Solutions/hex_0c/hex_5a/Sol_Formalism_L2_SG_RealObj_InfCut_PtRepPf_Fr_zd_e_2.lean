-- Prove2me | solution 2 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.zd_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:05:55.862156+00:00
-- url     : https://prove2.me/submissions/aafbed36-4f64-4027-b294-c2c41b50ac89

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
import Theorems.hex_a7.hex_c5.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_ze
import Theorems.hex_f5.hex_17.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_zd_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} (ε : Fin n → Bool)
variable {ε}
open Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
variable {r k : ℕ} (F : Fr ε r k)
namespace Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
theorem _root_.solution (a : Fin r) : hJ ε F.zd (F.e a) = 0 := by
  rw [F.zd_left, F.ze, mul_zero]
end Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
