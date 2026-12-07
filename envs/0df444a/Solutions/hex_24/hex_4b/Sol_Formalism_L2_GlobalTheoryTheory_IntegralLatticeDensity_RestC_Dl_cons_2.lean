-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.Dl_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:15:22.934089+00:00
-- url     : https://prove2.me/submissions/518c3fab-5f78-4f07-aa06-14f43b4d5188

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
local notation "Ser" => MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]
theorem solution (a : Matrix (Fin N') (Fin N) D.host.E) (l : List (Matrix (Fin N') (Fin N) D.host.E)) (F : Ser) :
    Dl lam (a :: l) F = der D lam a (Dl lam l F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
