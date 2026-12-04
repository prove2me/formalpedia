-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.eichL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:31:50.048437+00:00
-- url     : https://prove2.me/submissions/55fe65e4-dd2c-4d5b-89e3-93e5f3e929e1

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_e8.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealHermitianForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
theorem _root_.solution (u w : Fin n → ℂ) (κ : ℂ) (x : Fin n → ℂ) :
    eichL ε u w κ x = x + hJ ε w x • u - hJ ε u x • w + (κ * hJ ε u x) • u := rfl
end Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
