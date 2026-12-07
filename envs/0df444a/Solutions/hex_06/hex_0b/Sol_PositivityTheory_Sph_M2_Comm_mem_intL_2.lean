-- Prove2me | solution 2 for PositivityTheory.Sph.M2.Comm.mem_intL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:18.465663+00:00
-- url     : https://prove2.me/submissions/aebfa9ef-7be0-4fc5-9e03-4c4a87da1060

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_07.hex_40.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemRangeOfEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
open PositivityTheory.Sph.M2.Comm
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution (x : L) : x ∈ intL L ↔ Valued.v x ≤ (1 : WithZero (Multiplicative ℤ)) := by 
  exact Iff.rfl
