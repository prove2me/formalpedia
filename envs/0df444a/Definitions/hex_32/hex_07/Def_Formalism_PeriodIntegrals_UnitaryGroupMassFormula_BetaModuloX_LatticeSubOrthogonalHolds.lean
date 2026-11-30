-- Prove2me | Definitions.hex_32.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_LatticeSubOrthogonalHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_LatticeSubOrthogonalHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:28:55.118051+00:00
-- url     : https://prove2.me/theorems/3207cd7e-5c4a-555f-91a5-c833f2758c9b
-- title:
--   Lattice Sub Orthogonal Holds
-- statement:
--   Definitions and structural lemmas for Lattice Sub Orthogonal Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/LatticeSubOrthogonalHolds.lean

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
namespace PI.UnitaryGroupMassFormula.BetaModX
section Loc
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module (𝓞 E) V]
end Loc
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end PI.UnitaryGroupMassFormula.BetaModX


