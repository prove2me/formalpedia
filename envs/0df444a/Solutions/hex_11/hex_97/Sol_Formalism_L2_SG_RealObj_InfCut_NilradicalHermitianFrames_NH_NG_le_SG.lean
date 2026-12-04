-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG_le_SG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:06:51.438375+00:00
-- url     : https://prove2.me/submissions/6c82ce97-8f39-4ef3-9aa1-60866da5fc5c

import Mathlib
import Definitions.hex_3a.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SynthesizedVectorZPairing
import Definitions.hex_b2.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightInvOfModular
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n r : ℕ} (ε : Fin n → Bool) (e p : Fin r → Fin n → ℂ) (z : Fin n → ℂ)
namespace Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
theorem _root_.solution : NG ε e z ≤ UnitaryIsometries.RI.SG ε e z := fun _ hg => hg.1
end Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
