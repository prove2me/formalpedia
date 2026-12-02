-- Prove2me | solution 1 for ideal_lattice_basis
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:45:20.444878+00:00
-- url     : https://prove2.me/submissions/19305566-bce8-4611-ac3e-d5804dcb2fbe

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Formalism_PeriodIntegrals_IdealLattice
import Definitions.hex_54.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_Assemble
import Definitions.hex_5a.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_OKArea
import Definitions.hex_68.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_IdealBasis
import Definitions.hex_24.hex_f0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdealLattice
import Theorems.hex_9c.hex_9d.Thm_PI_IdealLatticeWork_okArea
import Theorems.hex_13.hex_93.Thm_PI_IdealLatticeWork_idealLattice_of
import Theorems.hex_29.hex_d0.Thm_PI_IdealLatticeWork_idealBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem solution : PI.IdealLattice := by
  first
  | exact (PI.IdealLatticeWork.idealLattice_of PI.IdealLatticeWork.okArea PI.IdealLatticeWork.idealBasis)
  | (intros; exact (PI.IdealLatticeWork.idealLattice_of PI.IdealLatticeWork.okArea PI.IdealLatticeWork.idealBasis))
  | (apply PI.IdealLatticeWork.idealBasis <;> first | assumption | infer_instance)
