-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.adjoint_long_weyl_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:22:38.982567+00:00
-- url     : https://prove2.me/submissions/b50eb390-63c6-4a27-b4e2-17fb64699ae3

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_dc.hex_79.Thm_Formalism_L2_SG_Pf_BH_Sw_w0Sq
import Theorems.hex_86.hex_32.Thm_Formalism_L2_SG_Pf_BH_long_weyl_element_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
theorem _root_.solution : adjH (w0B k r) = w0B k r := by
  have h1 : adjH (w0B k r) * w0B k r = 1 := (mem_UH_iff _).1 long_weyl_element_mem
  calc adjH (w0B k r) = adjH (w0B k r) * (w0B k r * w0B k r) := by rw [w0Sq k r, Matrix.mul_one]
    _ = (adjH (w0B k r) * w0B k r) * w0B k r := by rw [Matrix.mul_assoc]
    _ = w0B k r := by rw [h1, Matrix.one_mul]
end Formalism.L2.SG.Pf.BH.Sw
