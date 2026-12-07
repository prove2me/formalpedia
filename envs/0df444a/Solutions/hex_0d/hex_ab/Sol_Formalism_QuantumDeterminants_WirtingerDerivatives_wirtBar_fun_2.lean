-- Prove2me | solution 2 for Formalism.QuantumDeterminants.WirtingerDerivatives.wirtBar_fun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:53:52.575286+00:00
-- url     : https://prove2.me/submissions/3b286e8e-fd69-466b-9d0f-f57999ebde60

import Definitions.hex_6a.hex_69.Def_Formalism_FormalDegreeBessel_StatementWR
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.QuantumDeterminants.WirtingerDerivatives
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution (l : Fin m) (g : (Fin m → ℂ) → E) :
    wirtBar l g = fun y => Wc (Pi.single l 1) (Pi.single l Complex.I) Complex.I (fderiv ℝ g y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
