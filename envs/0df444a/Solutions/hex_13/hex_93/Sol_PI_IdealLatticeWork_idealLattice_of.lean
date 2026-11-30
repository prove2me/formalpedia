-- Prove2me | solution 1 for PI.IdealLatticeWork.idealLattice_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:07:00.426975+00:00
-- url     : https://prove2.me/submissions/58aac7fd-5251-4ade-b1a2-f40324bbd40c

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Formalism_PeriodIntegrals_IdealLattice
import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_AreaLat
import Definitions.hex_9e.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_IdealBasisAlt
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Definitions.hex_54.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_Assemble
import Theorems.hex_40.hex_ea.Thm_PI_IdealLatticeWork_okBasis
import Theorems.hex_7f.hex_9f.Thm_PI_IdealLatticeWork_assemble
import Theorems.hex_f0.hex_31.Thm_area_lattice_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PI PI.IdealLatticeWork
namespace PI.IdealLatticeWork
theorem _root_.solution (h1 : OKArea) (h2 : IdealBasis) : PI.IdealLattice :=
  assemble h1 h2 okBasis area_lattice_formula
end PI.IdealLatticeWork
