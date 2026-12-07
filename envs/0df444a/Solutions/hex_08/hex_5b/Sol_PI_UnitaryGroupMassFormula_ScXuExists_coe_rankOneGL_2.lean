-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.ScXuExists.coe_rankOneGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:07.878657+00:00
-- url     : https://prove2.me/submissions/52c7ac16-4d14-4c6d-bc74-365754e196f8

import Mathlib
import Definitions.hex_97.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LinDefs
import Definitions.hex_78.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LinBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScXuExists
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem solution (p q : Fin n → R) (c d : R) (h : c + d + c * d * (q ⬝ᵥ p) = 0) :
    ((rankOneUnitGL p q c d h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 + c • vecMulVec p q := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
