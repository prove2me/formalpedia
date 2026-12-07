-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.mem_intK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:49.711252+00:00
-- url     : https://prove2.me/submissions/8a6f9403-741d-4894-895a-3cc2f9fea1e2

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
theorem solution {x : X.G.Kf} : x ∈ X.intK ↔ ∃ a : X.G.O, algebraMap X.G.O X.G.Kf a = x := by 
  exact Iff.rfl
