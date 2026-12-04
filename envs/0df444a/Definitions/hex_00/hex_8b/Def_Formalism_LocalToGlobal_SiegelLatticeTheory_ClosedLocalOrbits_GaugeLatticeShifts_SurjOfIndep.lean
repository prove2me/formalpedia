-- Prove2me | Definitions.hex_00.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SurjOfIndep
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SurjOfIndep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:43:11.666204+00:00
-- url     : https://prove2.me/theorems/008b011f-a028-58f2-90f2-6df3f5e3e9cc
-- title:
--   Surj Of Indep
-- statement:
--   Definitions and structural lemmas for Surj Of Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SurjOfIndep.lean

import Mathlib
import Definitions.hex_b2.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightInvOfModular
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
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.RI
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n : ℕ} (ε : Fin n → Bool)
abbrev dl (i : Fin n) : Fin n → ℂ := Pi.single i 1
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.RI


