-- Prove2me | Definitions.hex_88.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BigCellDiagIff
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BigCellDiagIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:44:58.733026+00:00
-- url     : https://prove2.me/theorems/88a0c56e-1835-5c32-8f97-a8f59dc1a26a
-- title:
--   Big Cell Diag Iff
-- statement:
--   Definitions and structural lemmas for Big Cell Diag Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/BigCellDiagIff.lean

import Mathlib
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL


