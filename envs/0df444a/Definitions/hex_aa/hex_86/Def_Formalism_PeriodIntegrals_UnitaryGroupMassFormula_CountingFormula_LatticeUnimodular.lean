-- Prove2me | Definitions.hex_aa.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeUnimodular
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeUnimodular
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:55:23.179873+00:00
-- url     : https://prove2.me/theorems/aa861457-2100-5e6c-ac79-bbbb7eb1b089
-- title:
--   Lattice Unimodular
-- statement:
--   Definitions and structural lemmas for Lattice Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LatticeUnimodular.lean

import Mathlib
import Definitions.hex_76.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeFlagExists
import Definitions.hex_87.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordLInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Unimod
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {f : Fin D.R.rS → (VS D).V}
  {M : Submodule (𝓞 D.host.E) (WbQ D F0)}
end Unimod
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


