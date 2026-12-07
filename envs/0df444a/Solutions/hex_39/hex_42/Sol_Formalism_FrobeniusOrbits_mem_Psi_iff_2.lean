-- Prove2me | solution 2 for Formalism.FrobeniusOrbits.mem_Psi_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:15.777307+00:00
-- url     : https://prove2.me/submissions/c83e73e6-31e7-45d4-a1cc-5db9462c12d2

import Mathlib
import Definitions.hex_a4.hex_c9.Def_Formalism_TameInertiaTowers_StatementField
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
open scoped Pointwise
noncomputable section
open Formalism Formalism.FrobeniusOrbits
open Formalism.TwoAdicCyclotomicDecomposition
theorem solution {e : ℕ} (g : GG e) : g ∈ Psi e ↔ g.1.2 = 1 := by 
  exact Iff.rfl
