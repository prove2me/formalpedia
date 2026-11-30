-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.delSq_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:02:20.879574+00:00
-- url     : https://prove2.me/submissions/f423eac8-2c9b-485a-95b9-78f359b78388

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_cb.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_anti
import Theorems.hex_5a.hex_fa.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_weyl_eq_dual
import Theorems.hex_77.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dualWeyl_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (sg : DomWeight n) : FiniteDimensional ℂ (delSq ℂ n sg) := by
  unfold delSq
  rw [weyl_eq_dual n n le_rfl _ (natW_anti sg)]
  exact dualWeyl_fd n n _
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
