-- Prove2me | solution 2 for ideal_lattice_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:14:14.14788+00:00
-- url     : https://prove2.me/submissions/403acdff-a32b-4eda-a252-045f35b4c398

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Formalism_PeriodIntegrals_IdealLattice
import Definitions.hex_54.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_Assemble
import Definitions.hex_5a.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_OKArea
import Definitions.hex_68.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_IdealBasis
import Definitions.hex_24.hex_f0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdealLattice
import Theorems.hex_29.hex_d0.Thm_PI_IdealLatticeWork_idealBasis
import Theorems.hex_13.hex_93.Thm_PI_IdealLatticeWork_idealLattice_of
import Theorems.hex_9c.hex_9d.Thm_PI_IdealLatticeWork_okArea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.IdealLattice :=
  PI.IdealLatticeWork.idealLattice_of PI.IdealLatticeWork.okArea PI.IdealLatticeWork.idealBasis
