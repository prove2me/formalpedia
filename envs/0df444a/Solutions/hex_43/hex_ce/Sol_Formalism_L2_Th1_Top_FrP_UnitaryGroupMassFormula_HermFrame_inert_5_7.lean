-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.inert_5_7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:11:58.908433+00:00
-- url     : https://prove2.me/submissions/53d1071b-ab00-4533-b9a2-2c72e60aa0bc

import Definitions.hex_58.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_IsUnitaryK
import Definitions.hex_bb.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Inert57

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution : ¬ ∃ a : ZMod 5, a ^ 2 = -((7 : ℕ) : ZMod 5) := by decide
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
