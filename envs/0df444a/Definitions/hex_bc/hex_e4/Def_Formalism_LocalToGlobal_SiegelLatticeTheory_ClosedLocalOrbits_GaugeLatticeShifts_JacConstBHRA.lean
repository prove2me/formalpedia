-- Prove2me | Definitions.hex_bc.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHRA
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHRA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:18:02.092973+00:00
-- url     : https://prove2.me/theorems/bce481d2-fc33-5449-98e4-ea89b14991b1
-- title:
--   Jac Const BHRA
-- statement:
--   Definitions and structural lemmas for Jac Const BHRA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHRA.lean

import Mathlib
import Definitions.hex_8b.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHR
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
namespace Formalism.L2.SG.Pf.BH
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf
abbrev dG (k r : ℕ) : ℕ := Module.finrank ℝ (Formalism.MainNotions.S.lieE (UH (Hpk k r)))
end Formalism.L2.SG.Pf.BH


