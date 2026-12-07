-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.LCG.DIdx.absNorm_eq_index
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:27:26.07357+00:00
-- url     : https://prove2.me/submissions/87df16b7-a8b8-47bf-bf10-2fca5d2cc72d

import Mathlib
import Definitions.hex_0d.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexDefs
import Definitions.hex_7f.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LCG
open PI.UnitaryGroupMassFormula.LCG.DIdx
theorem solution {S : Type} [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S] [Module.Finite ℤ S]
    (I : Ideal S) : Ideal.absNorm I = I.toAddSubgroup.index := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
