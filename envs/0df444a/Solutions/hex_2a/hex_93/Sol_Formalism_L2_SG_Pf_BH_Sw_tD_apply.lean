-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.tD_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:50:46.995484+00:00
-- url     : https://prove2.me/submissions/46b438ac-cc79-42e4-81d3-964c1f9f028b

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso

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
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.Sw
theorem _root_.solution (x : Fin r → ℂ) (i j : Fin (2 * r + k + 1)) :
    tD k r x i j = if i = j then dv k r x i else 0 := by
  unfold tD; rw [Matrix.diagonal_apply]
end Formalism.L2.SG.Pf.BH.Sw
