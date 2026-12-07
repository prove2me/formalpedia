-- Prove2me | solution 2 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc.toZMod_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:03.699787+00:00
-- url     : https://prove2.me/submissions/2dd60d22-e571-4cb9-8956-a6dcab82012e

import Definitions.hex_58.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_IsUnitaryK
import Definitions.hex_f2.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocPad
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
open Formalism.L2.Th1.Top.FrP
variable (l : ℕ) [Fact l.Prime]
theorem solution (k : ℕ) : PadicInt.toZMod (k : ℤ_[l]) = (k : ZMod l) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
