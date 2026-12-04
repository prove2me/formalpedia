-- Prove2me | Definitions.hex_da.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HpkMulVecEs
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HpkMulVecEs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:46:04.075983+00:00
-- url     : https://prove2.me/theorems/da72d5de-6918-5ead-a65f-b809a38a8f33
-- title:
--   Hpk Mul Vec Es
-- statement:
--   Definitions and structural lemmas for Hpk Mul Vec Es, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HpkMulVecEs.lean

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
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
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.PF
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
section Hpk
variable (k r : ℕ)
end Hpk
def hypG (r : ℕ) (i j : Fin (r + r)) : ℂ :=
  Fin.append (fun a => Fin.append (fun b => if a = b then (2 : ℂ) else 0) (fun _ => 0) j)
    (fun a => Fin.append (fun _ => 0) (fun b => if a = b then (-2 : ℂ) else 0) j) i
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.PF
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL


