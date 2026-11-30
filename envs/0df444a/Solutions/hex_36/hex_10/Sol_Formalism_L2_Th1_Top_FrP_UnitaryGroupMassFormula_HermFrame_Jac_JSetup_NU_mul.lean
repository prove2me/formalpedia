-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.NU_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:06:26.24819+00:00
-- url     : https://prove2.me/submissions/2c417778-c802-442b-85d4-fc0fe30683cc

import Mathlib
import Definitions.hex_47.hex_36.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac
variable {K : Type*} [Field K] (S : JSetup K)
open Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
theorem _root_.solution {x z : K} (hz : z ∈ S.O) (hx : S.NU x) : S.NU (z * x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨z * a, S.O.mul_mem hz ha, by ring⟩
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
