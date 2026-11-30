-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.tv_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:11:30.374325+00:00
-- url     : https://prove2.me/submissions/fd883a1a-2d3d-48ad-aae8-526ac78c58c4

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Theorems.hex_f5.hex_2a.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_tv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution (u : Fin n → ℂ) (ξ : ℂ) {p : Fin n → ℂ} (hp : hJ ε u p = 0) : tv ε u ξ *ᵥ p = p := by
  rw [tv_apply, hp, mul_zero, zero_smul, sub_zero]
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
