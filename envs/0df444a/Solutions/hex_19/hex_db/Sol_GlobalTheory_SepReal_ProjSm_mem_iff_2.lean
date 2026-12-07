-- Prove2me | solution 2 for GlobalTheory.SepReal.ProjSm.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:24.877505+00:00
-- url     : https://prove2.me/submissions/a7758a83-b8d7-46f8-b7a9-7bc91a80b747

import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.ProjSm
variable {m : ℕ}
theorem solution (ε : Fin m → Bool) (g : Mat m) : g ∈ UJset ε ↔ gᴴ * Formalism.REAL.Jm ε * g = Formalism.REAL.Jm ε := by 
  exact Iff.rfl
