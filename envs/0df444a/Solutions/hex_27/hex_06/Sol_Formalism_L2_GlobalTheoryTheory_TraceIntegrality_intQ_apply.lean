-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.intQ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:21:12.588418+00:00
-- url     : https://prove2.me/submissions/904c9801-f8b8-40fa-88ee-9c381493df05

import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex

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
theorem _root_.solution (r n : ℕ) (q : MvPolynomial (Fin r × Fin n) ℤ) : intQ r n q = map (Int.castRingHom ℚ) q := rfl
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
